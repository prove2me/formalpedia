-- Prove2me | Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
-- name    : Tile_Construction_Passes_Delay_DepositRepairContacts_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:52:47.532602+00:00
-- url     : https://prove2.me/theorems/61ba88f0-c504-59dc-a671-535b5b8ce3e2
-- title:
--   Passes.Delay.DepositRepairContacts and 7 more modules
-- statement:
--   Definition layer of 8 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin`, `Tile.Construction.Passes.Lift.ProbeStationGeometry`, `Tile.Construction.Passes.Fup.IdentityWalk`, `Tile.Construction.Passes.Cbp.Residue`, `Tile.Construction.Passes.Lift.LftCopyReceiver`, `Tile.Construction.Passes.Tdn.RouteReceiving`, `Tile.Construction.Passes.Out.BtermLiftRegistration`, `Tile.Construction.Passes.Delay.DepositRepairContacts`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/Tdn12PrefixReaderJoin.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/ProbeStationGeometry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/IdentityWalk.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/Residue.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/LftCopyReceiver.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/RouteReceiving.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/BtermLiftRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositRepairContacts.lean

import Definitions.hex_1c.hex_a0.Def_Tile_Construction_Passes_Fup_TemplateTables
import Definitions.hex_6c.hex_89.Def_Tile_Construction_Platform_StaticContracts
import Definitions.hex_9c.hex_c0.Def_Tile_Construction_Chain_Chain
import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Definitions.hex_b2.hex_fd.Def_Tile_Construction_Passes_Lift_ProbeNumericGeometry
import Definitions.hex_df.hex_56.Def_Tile_Construction_Prefix_ReaderChainMaterial

-- source: Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.PrefixReader

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Prefix.ReaderRetFrame

open Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderChainJoin

open Tile.Construction.Prefix.ReaderChainMaterial

open Tile.Construction.Probe.RowReset (posCell)

/-- The bit of the delivered word at column `j` (`false` out of range). -/
def bitAt {C M : ℕ} (I : DeliveredInput C M) (j : ℕ) : Bool := (I.word[j]?).getD false

/-- The stored input/read blocker at every station: `(32j+2, 2(1-b_j), 0)`. -/
def inputReadCells (C M : ℕ) (I : DeliveredInput C M) : Finset (Position 3) :=
  (Finset.range I.word.length).image
    (fun j : ℕ => cp (j : ℤ) (posCell (readGuard (bitAt I j))))

/-- The nonfinal Q6SER exit guard, `0 ≤ j < L - 1`: `(32j+31,2,0)`. -/
def nonfinalExitGuards (C M : ℕ) (I : DeliveredInput C M) : Finset (Position 3) :=
  (Finset.range (I.word.length - 1)).image
    (fun j : ℕ => cp (j : ℤ) (posCell (exitGuard false)))

/-- The final Q6SER next-LU blocker/cap: `(32L-1,1,1)`. -/
def finalCap (C M : ℕ) (I : DeliveredInput C M) : Position 3 :=
  cp ((I.word.length : ℤ) - 1) (posCell (exitGuard true))

/-- The initial Q6SER launch parent: `(-1,1,0)`. -/
def initialGate : Position 3 := pos (-1) 1 0

/-- **§1.2.** The full occupied table a TDN_12/PFX writer must supply at
Q6SER entry: the input read blockers, the nonfinal exit guards, the final
cap, the initial launch parent, and the inherited `drpStop`. -/
def entryOcc (C M : ℕ) (I : DeliveredInput C M) : Finset (Position 3) :=
  inputReadCells C M I ∪ nonfinalExitGuards C M I ∪ {finalCap C M I} ∪
    {initialGate} ∪ {drpStop}

section Table

variable {C M : ℕ} (I : DeliveredInput C M)

end Table

end

end Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin



end

-- source: Tile.Construction.Passes.Lift.ProbeStationGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeStationGeometry

open Tile.Construction.Probe.Lu (sourceParity)

open ProbeState (sourceState)

/-- The unchanged numeric station and the typed station at its translated
state have exactly the same ordered positions. Tile-label correspondence
is separate; this theorem transports only the established emitted-bit flag. -/
theorem station_positions_eq (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.Q6serGen.PState) (b : Bool) :
    (Tile.Construction.Probe.Probe.localMoves p s b).map Prod.fst =
      (Tile.Construction.Prefix.ProbeStation.stationPiece (sourceParity p) (sourceState s) b).map
        Prod.fst := by
  rw [Tile.Construction.Passes.Lift.ProbeNumericGeometry.numeric_positions,
    Tile.Construction.Passes.Lift.ProbeGeometry.station_geometry,
    Tile.Construction.Passes.Lift.ProbeTransition.pdelta_written]

end Tile.Construction.Passes.Lift.ProbeStationGeometry



end

-- source: Tile.Construction.Passes.Fup.IdentityWalk
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityWalk

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (directions)

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Lift.Lift1J (Parity dirF searchDir stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (dirR TR LoR WR HR)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.TemplateTables (FLab Pl pl shP par stationP prefixP segP headP exitOf stepT walkT stationRt segRt prefixRt stationWalkB segWalkB prefixWalkB headWalkB dirFL idS)

open Tile.Construction.Passes.Fup.IdentityTiles (stationLab routeLab stL_eq IdState)

/-- The receiving face of a label whose state is `idS`: a private label is received as in the
station of shape `(p, b, b)`. -/
def idDir : FLab → Direction 3
  | .inl (.rdr _ _ l) => dirF l
  | .inl (.prv p _ b l) => searchDir p b b l
  | .inr r => dirR r

/-- A placement whose labels all carry the state `idS`. -/
def IdTile (x : Pl) : Prop := ∀ d γ, x.2 d = some γ → IdState γ

/-- `Tile.Construction.Passes.Fup.TemplateTables.stepT` with the receiving face `idDir`. -/
def idStep (a b : Pl) (d : Direction 3) : Bool :=
  match a.2 d with
  | some γ => !isLaunch γ && decide (idDir γ = d.opposite) && decide (b.2 d.opposite = some γ)
  | none => false

/-- `Tile.Construction.Passes.Fup.TemplateTables.walkT` with the step `idStep`. -/
def idWalk : List Cell → List Pl → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, a :: b :: rest =>
      decide (cellNbr a.1 (cellDir a.1 b.1) = b.1) && decide (b.1 ∉ occupied) &&
      idStep a b (cellDir a.1 b.1) &&
      ((directions 3).all fun d => decide (d = cellDir a.1 b.1) ||
        decide (cellNbr a.1 d ∈ occupied) || (a.2 d).isNone) &&
      idWalk (a.1 :: occupied) (b :: rest)

/-- Station `b` of parity `p`. -/
def idStationP (p : Parity) (b : Bool) : List Pl := (stationL p b b).map (pl 0 (stationLab p b))

/-- The return prefix, in the last station's frame. -/
def idPrefixP (p : Parity) : List Pl := (TR.map (pl (-31) (routeLab p))).map (shP 31)

/-- A segment, in its station's frame. -/
def idSegP (p : Parity) (east : Bool) : List Pl :=
  ((LoR east ++ WR).map (pl (-31) (routeLab p))).map (shP 31)

/-- The head, in the westmost station's frame. -/
def idHeadP (p : Parity) : List Pl := (HR.map (pl 1 (routeLab p))).map (shP (-1))

/-- All placements of a list carry the state `idS`. -/
def AllId (L : List Pl) : Prop := ∀ x ∈ L, IdTile x

/-- A station and its exit (`Tile.Construction.Passes.Fup.TemplateTables.stationRt`). -/
def idStationRt (p b final : Bool) : List Pl :=
  idStationP (par p) b ++
    if final then exitOf (idPrefixP (par p)) ((31 : ℤ), (2 : ℤ), (0 : ℤ))
    else exitOf (idStationP (par p) false) ((31 : ℤ), (1 : ℤ), (1 : ℤ))

/-- A segment and its exit (`Tile.Construction.Passes.Fup.TemplateTables.segRt`). -/
def idSegRt (p east final : Bool) : List Pl :=
  idSegP (par p) east ++
    if final then exitOf (idHeadP (par p)) ((-1 : ℤ), (8 : ℤ), (6 : ℤ))
    else exitOf (idSegP (par p) false) ((-1 : ℤ), (8 : ℤ), (4 : ℤ))

/-- The return prefix and its exit (`Tile.Construction.Passes.Fup.TemplateTables.prefixRt`). -/
def idPrefixRt (p : Bool) : List Pl :=
  idPrefixP (par p) ++ exitOf (idSegP (par p) true) ((31 : ℤ), (8 : ℤ), (4 : ℤ))

/-- The walk of a station. -/
def idStationWalk (p b final : Bool) : Bool :=
  idWalk [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
    (idStationRt p b final)

/-- The walk of a segment. -/
def idSegWalk (p east final : Bool) : Bool :=
  idWalk [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
      if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
    (idSegRt p east final)

/-- The walk of the return prefix. -/
def idPrefixWalk (p : Bool) : Bool :=
  idWalk [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))] (idPrefixRt p)

/-- The walk of the head. -/
def idHeadWalk (p : Bool) : Bool := idWalk [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (idHeadP (par p))

end Tile.Construction.Passes.Fup.IdentityWalk



end

-- source: Tile.Construction.Passes.Cbp.Residue
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Residue

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

/-- The existing SELECT certificate at each even installed table. -/
def evenTable : Fin 4 → BFSelectTable
  | 0 => BF.selTable
  | 1 => BF1e.selTable
  | 2 => BF2e.selTable
  | 3 => BF3e.selTable

/-- A grammar-valid untaken SELECT body: fifteen one-pair counter fields
and one probe bit. The table part is handled by its existing symbol theorem. -/
def minimalContent : Content where
  n := 0
  dig := (false,false)
  cb := List.replicate 15 [(false,false)]
  tab := fun _ _ => []
  probe := [false]

def minimalMarks : Marks := ⟨none,none,none,none,none,none⟩

def minimalBody : List Sym := rowF minimalContent minimalMarks

def minimalOutput : List Sym :=
  rowF minimalContent ⟨none,some 0,none,none,none,none⟩

def untaken : SState := ⟨true,false,false,0,none⟩

def minimalPairs : List (Bool × Bool) :=
  (true,false) :: actBitsF (fun _ => Act.skip) Data.q0 minimalBody

/-- A single forced flag in the one LIVE segment is a genuine SELECT TAKE.
All other segments are inactive, so there is no second TAKE action. -/
def takenContent : Content := { minimalContent with n := 1, tab := fun _ _ => [.f] }

def takenMarks : Marks := selInMarks (1,0)

def takenBody : List Sym := rowF takenContent takenMarks

def takenOutput : List Sym := rowF takenContent (selOutMarks (1,0) (some 0))

def takenState : SState := ⟨true,false,false,0,some 0⟩

def takenPairs : List (Bool × Bool) :=
  (true,false) :: actBitsF (fun _ => Act.take) Data.q0 takenBody

/-- The installed E post-image, written exactly as in C6. -/
def EPost (side : Fin 4) (odd : Bool) (finish : Nat) : Prop :=
  ∃ state output, InstalledCbp.A1 side odd state ∧
    InstalledCbp.Path side odd state InstalledCbp.endBits output finish

end Tile.Construction.Passes.Cbp.Residue



end

-- source: Tile.Construction.Passes.Lift.LftCopyReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef)

/-- The actual route entries, excluding the prospective one-face LU. -/
def actualE : List Tile.Construction.Passes.Lift.Lift1RouteJ.EntR :=
  Tile.Construction.Passes.Lift.Lift1RouteJ.eT ++ Tile.Construction.Passes.Lift.Lift1RouteJ.eLo
      true ++ Tile.Construction.Passes.Lift.Lift1RouteJ.eLo false ++
    Tile.Construction.Passes.Lift.Lift1RouteJ.eW ++ Tile.Construction.Passes.Lift.Lift1RouteJ.eH

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

def NoTilde (s : String) : Prop := '~' ∉ s.toList

instance (s : String) : Decidable (NoTilde s) :=
    inferInstanceAs (Decidable ('~' ∉ s.toList))

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.Construction.Passes.Lift.LftCopyGrammar

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

/-- Internal witnesses are original source entries, not an additional field of
an occurrence or a proposed classification of arbitrary inventory tiles. -/
inductive SourceInput where
  | liftStation (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
      (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b))
  | liftRoute (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
      (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
  | copyStation (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
      (en : Ent) (hen : en ∈ ents p b b)
  | copyRoute (p : Parity) (j : Pass) (mu : Mode)
      (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)

def SourceInput.tile : SourceInput → PhysicalTile 3 String
  | .liftStation p s b en _ => Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en
  | .liftRoute p k en _ => Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en
  | .copyStation p j mu b en _ => copyStationTile p j mu b en
  | .copyRoute p j mu en _ => copyRouteTile p j mu en

def SourceInput.label : SourceInput → String
  | .liftStation p s b en _ => spellG (tag p s b (inLab en))
  | .liftRoute p k en _ => Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k
                              (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)
  | .copyStation p j mu b en _ => spellG2 j mu (tag p identityState b (inLab en))
  | .copyRoute p j mu en _ => Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
                                  (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)

def SourceInput.dir : SourceInput → Direction 3
  | .liftStation _ _ _ en _ => en.ind
  | .liftRoute _ _ en _ => en.ind
  | .copyStation _ _ _ _ en _ => en.ind
  | .copyRoute _ _ _ en _ => en.ind

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

/-- Literal constructor heads of the four actual input domains. Only the
original LIFT state/key field is inspected; numeric fields and all source
contexts remain symbolic. The genuine CBP launch is treated separately. -/
def heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kLFT",
   "c43-r1-north[north17[base,lo[o,o:kLFT",
   "c43-r1-north[north17[base,ln[e,e:kLFT",
   "c43-r1-north[north17[base,ln[o,o:kLFT",
   "c43-r1-north[north17[base,bi[e,e:kLFT",
   "c43-r1-north[north17[base,bi[o,o:kLFT",
   "c43-r1-north[north17[base,cp[e,e:kLFT",
   "c43-r1-north[north17[base,cp[o,o:kLFT",
   "c43-r1-north[north17[base,branch[e,e:kLFT",
   "c43-r1-north[north17[base,branch[o,o:kLFT",
   "c43-r1-north[north17[base,q[e,e:kLFT",
   "c43-r1-north[north17[base,q[o,o:kLFT",
   "c43-r1-north[north17[base,d[e,e:kLFT",
   "c43-r1-north[north17[base,d[o,o:kLFT",
   "c43-r1-north[north17[base,sa[e,e:kLFT",
   "c43-r1-north[north17[base,sa[o,o:kLFT",
   "c43-r1-north[north17[base,store[e,e:kLFT",
   "c43-r1-north[north17[base,store[o,o:kLFT",
   "c43-r1-north[north17[base,np[e,e:kLFT",
   "c43-r1-north[north17[base,np[o,o:kLFT",
   "c43-r1-north[north17[base,even-jog[e,e:kLFT",
   "c43-r1-north[north17[base,even-jog[o,o:kLFT",
   "c43-r1-north[north17[base,even-drop[e,e:kLFT",
   "c43-r1-north[north17[base,even-drop[o,o:kLFT",
   "c43-r1-north[north17[base,odd-repair[e,e:kLFT",
   "c43-r1-north[north17[base,odd-repair[o,o:kLFT",
   "c43-r1-north[north17[base,return[e,e:kLFT",
   "c43-r1-north[north17[base,return[o,o:kLFT",
   "c43-r1-north[north17[bridge,e,e:kLFT",
   "c43-r1-north[north17[bridge,o,o:kLFT",
   "c43-r1-guide-in[e,LFT",
   "c43-r1-guide-in[o,LFT",
   "c43-r1-edge[guide,e,LFT",
   "c43-r1-edge[guide,o,LFT",
   "c43-r1-guide-fork[e,LFT",
   "c43-r1-guide-fork[o,LFT",
   "c43-r1-reset-start[e,LFT",
   "c43-r1-reset-start[o,LFT",
   "c43-r1-edge[tail,",
   "c43-r1-reset-tail-fork[",
   "c43-r1-reset-lower[",
   "c43-r1-edge[lower,",
   "c43-r1-reset-west-in[",
   "c43-r1-edge[west,",
   "c43-r1-reset-arrive[",
   "c43-r1-reset-upper[",
   "c43-r1-edge[head,",
   "c43-r1-shear[lft,"]

/-- What follows `port[` in a base source head: parity and the root letter `L` of `LFT`. -/
def eL : List Char := ['e', ',', 'e', ':', 'k', 'L']

def oL : List Char := ['o', ',', 'o', ':', 'k', 'L']

/-- The source roles of the edge-head constructor. -/
inductive EdgeHead where
  | guide | tail | lower | west | head

def EdgeHead.word : EdgeHead → String
  | .guide => "guide"
  | .tail => "tail"
  | .lower => "lower"
  | .west => "west"
  | .head => "head"

/-- The constructor words of the nonbase input heads. -/
inductive OtherTag where
  | north
  | guide
  | edge (port : EdgeHead)
  | reset
  | shear

def OtherTag.word : OtherTag → String
  | .north => "north"
  | .guide => "guide"
  | .edge port => "edge[" ++ port.word
  | .reset => "reset"
  | .shear => "shear"

/-- Source constructor words and their original suffixes, in input order. -/
def otherHeadSources : List (OtherTag × String) :=
  [(.north, "[north17[bridge,e,e:kLFT"),
   (.north, "[north17[bridge,o,o:kLFT"),
   (.guide, "-in[e,LFT"),
   (.guide, "-in[o,LFT"),
   (.edge .guide, ",e,LFT"),
   (.edge .guide, ",o,LFT"),
   (.guide, "-fork[e,LFT"),
   (.guide, "-fork[o,LFT"),
   (.reset, "-start[e,LFT"),
   (.reset, "-start[o,LFT"),
   (.edge .tail, ","),
   (.reset, "-tail-fork["),
   (.reset, "-lower["),
   (.edge .lower, ","),
   (.reset, "-west-in["),
   (.edge .west, ","),
   (.reset, "-arrive["),
   (.reset, "-upper["),
   (.edge .head, ","),
   (.shear, "[lft,")]

/-- Render a source head without restricting its suffix. -/
def renderOtherHead (item : OtherTag × String) : String :=
  "c43-r1-" ++ item.1.word ++ item.2

def headsOther : List String :=
  ["c43-r1-north[north17[bridge,e,e:kLFT",
   "c43-r1-north[north17[bridge,o,o:kLFT",
   "c43-r1-guide-in[e,LFT",
   "c43-r1-guide-in[o,LFT",
   "c43-r1-edge[guide,e,LFT",
   "c43-r1-edge[guide,o,LFT",
   "c43-r1-guide-fork[e,LFT",
   "c43-r1-guide-fork[o,LFT",
   "c43-r1-reset-start[e,LFT",
   "c43-r1-reset-start[o,LFT",
   "c43-r1-edge[tail,",
   "c43-r1-reset-tail-fork[",
   "c43-r1-reset-lower[",
   "c43-r1-edge[lower,",
   "c43-r1-reset-west-in[",
   "c43-r1-edge[west,",
   "c43-r1-reset-arrive[",
   "c43-r1-reset-upper[",
   "c43-r1-edge[head,",
   "c43-r1-shear[lft,"]

/-- The input grammar fixes its first, fifth and eighth characters. -/
def HeadShape (h : String) : Prop :=
  h.toList[0]? = some 'c' ∧
  h.toList[4]? = some 'r' ∧
    (h.toList[7]? = some 'n' ∨
     h.toList[7]? = some 'g' ∨
     h.toList[7]? = some 'e' ∨
     h.toList[7]? = some 'r' ∨
     h.toList[7]? = some 's') ∧
  (h.toList[7]? = some 'e' →
    ∃ c, h.toList[12]? = some c ∧ c ≠ 'Q')

abbrev Ns (s : String) : Prop := HeadIn heads s

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName

def LiteralHead (value : String) : Prop := value ∈ heads

instance (value : String) : Decidable (LiteralHead value) :=
  inferInstanceAs (Decidable (value ∈ heads))

/-- The source heads as character lists (tied to `heads` once, below). -/
def headsC : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'n', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'n', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'i', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'i', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'c', 'p', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'c', 'p', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'q', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'q', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'd', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'd', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 's', 'a', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 's', 'a', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'n', 'p', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e', ',', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ',', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e', ',', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'L', 'F', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i', 'l', '-', 'f', 'o', 'r', 'k', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l', 'o', 'w', 'e', 'r', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l', 'o', 'w', 'e', 'r', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w', 'e', 's', 't', '-', 'i', 'n', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w', 'e', 's', 't', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a', 'r', 'r', 'i', 'v', 'e', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u', 'p', 'p', 'e', 'r', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h', 'e', 'a', 'd', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 's', 'h', 'e', 'a', 'r', '[', 'l', 'f', 't', ',']]

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore

/-- Some original Q6 reset-route ports share a constructor prefix with LIFT.
Their source words omit L; the Q6SEAL marker constructors instead separate
at their literal source tag. Neither alternative changes their source faces. -/
def NoL (s : String) : Prop := 'L' ∉ s.toList

instance (s : String) : Decidable (NoL s) :=
  inferInstanceAs (Decidable ('L' ∉ s.toList))

def Away (s : String) : Prop :=
  ∃ prefixValue rest, Sep prefixValue SourceNamespace.heads ∧ s = prefixValue ++ rest

def Foreign (s : String) : Prop := NoL s ∨ Away s

/-- A tag differs at a position fixed by every input head. -/
abbrev HeadMismatch (tag : String) : Prop :=
  (tag.toList[0]? ≠ none ∧ tag.toList[0]? ≠ some 'c') ∨
  (tag.toList[4]? ≠ none ∧ tag.toList[4]? ≠ some 'r') ∨
  (tag.toList[7]? ≠ none ∧
    tag.toList[7]? ≠ some 'n' ∧
    tag.toList[7]? ≠ some 'g' ∧
    tag.toList[7]? ≠ some 'e' ∧
    tag.toList[7]? ≠ some 'r' ∧
    tag.toList[7]? ≠ some 's') ∨
  (tag.toList[7]? = some 'e' ∧ tag.toList[12]? = some 'Q')

/-- Source namespace constructors that are disjoint from the LIFT input grammar. -/
inductive ForeignTag where
  | word | down | drop | framedBlock | framedDrop | q6 | q6Edge

def ForeignTag.spell : ForeignTag → String
  | .word => "c43-w"
  | .down => "z"
  | .drop => "D"
  | .framedBlock => "c43-r1-B"
  | .framedDrop => "c43-r1-D"
  | .q6 => "c43-r1-Q"
  | .q6Edge => "c43-r1-edge[Q"

abbrev FaceForeign (F : Tile.Construction.Family.Family String) : Prop :=
  F.FaceLabelsIn (fun _ label => Foreign label)

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Travel.TrvStationOrient (rot)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute)

open SourceMembership (actualE)

variable {L' : Type} [DecidableEq L']

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal



end

-- source: Tile.Construction.Passes.Tdn.RouteReceiving
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN spellN spellG)

open Tile.Construction.Passes.Tdn.RouteOrient (rTile)

/-- Exactly the five original emitted blocks; no prospective LU. -/
def actualE : List EntR := eT ++ eLo true ++ eLo false ++ eW ++ eH

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm xp)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab readerTileL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN spellG)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

/-- The literal original first-station tile, including all six faces. -/
def firstLO3 (j : Pass) (p : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Passes.Tdm.North.tile2 zm (Tile.Construction.Passes.Tdn.Core.lo j p 3) xp
    (Tile.Construction.Passes.Tdn.Station.localLab j p "ln" [toString 0])

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

def extraHeads : List String :=
  ["c43-r1-reset-start[e,TDN", "c43-r1-reset-start[o,TDN",
   "c43-r1-reset-start[e,Q6SER-land]", "c43-r1-reset-start[o,Q6SER-land]",
   "c43-r1-shear[tdn,"]

def SepChars (P H : List (List Char)) : Prop :=
  ∀ p ∈ P, ∀ h ∈ H, ¬ p <+: h ∧ ¬ h <+: p

instance (P H : List (List Char)) : Decidable (SepChars P H) := by
  unfold SepChars
  infer_instance

def Away (a : String) : Prop := ∃ pre rest, Sep pre extraHeads ∧ a = pre ++ rest

end Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Tdn.RouteReceiving



end

-- source: Tile.Construction.Passes.Out.BtermLiftRegistration
section

set_option autoImplicit false

open Tile.Checker.FiniteSingletonTrace in
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Lift.Lift1J.stockG

namespace Tile.Construction.Passes.Out.BtermLiftOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Delay.DepositRepairStock

abbrev BtermHeads : List String :=
  [Tile.Construction.Family.SelectKeyedRoute.launchSpell 0 true .bterm,
   Tile.Construction.Family.SelectKeyedRoute.launchSpell 0 false .bterm]

def launchLabel (side : Fin 4) (odd : Bool) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm)

def BStem (l : String) : Prop :=
  ∃ p rest, Sep p BtermHeads ∧ l = p ++ rest

abbrev FaceB (F : Tile.Construction.Family.Family String) : Prop :=
  F.FaceLabelsIn (fun _ l => BStem l)

namespace BtermZ10B

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end BtermZ10B

def Owner : Fam → Prop
  | .f _ | .cbp _ => True
  | _ => False

end Tile.Construction.Passes.Out.BtermLiftOwnership

namespace Tile.Construction.Passes.Out.BtermLiftContact

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (GLab LL Ent ents tag tag' relabel spellG spellC recvTile readerTileL)

open Tile.Construction.Passes.Lift.Lft1Control (initial)

open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile)

open Tile.Construction.Passes.Lift.LftCopyGrammar (unpaint StationFace RecvCopy RouteFace)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

def initialLabel (p : Parity) : String :=
  northPortSpell (.lo p initial 3)

def initialLU (p : Parity) : PhysicalTile 3 String :=
  Tile.Construction.Passes.Lift.Lft1Reader.readerTile p initial false .lu

end Tile.Construction.Passes.Out.BtermLiftContact

namespace Tile.Construction.Passes.Out.BtermLiftCbp

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

abbrev HNorth : List String := ["c43-r1-north"]

end Tile.Construction.Passes.Out.BtermLiftCbp

namespace Tile.Construction.Passes.Out.BtermLiftF

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.F0TaggedCore (FGlue render)

open Tile.Construction.Passes.Out.BtermLiftContact (initialLabel initialLU)

end Tile.Construction.Passes.Out.BtermLiftF

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Family.SelectKeyedRoute (sourceFaces spell)

noncomputable section

end

end Tile.Construction.Passes.Out.BtermLiftRegistration

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

end Tile.Construction.Passes.Out.BtermLiftRegistration



end

-- source: Tile.Construction.Passes.Delay.DepositRepairContacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairContacts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Delay.StructuralRoutePrefix (point prior)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam E N
    starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

def lastIndex (a : Params) : Fin (newPoints a).length :=
  ⟨(newPoints a).length-1,by
    obtain ⟨rest,hr⟩ := newPoints_start a
    simp only [hr,List.length_cons] at *
    omega⟩

/-- This parameter is the actual state produced by the source transition. -/
def nextParams (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (ph : Nat) (bit first final : Bool)
    (hk : keyOf (delta s b).2 = .deposit ph bit first final) : Params :=
  (μ,p,⟨(delta s b).2,ph,bit,first,final,hk⟩)

end Tile.Construction.Passes.Delay.DepositRepairContacts



end



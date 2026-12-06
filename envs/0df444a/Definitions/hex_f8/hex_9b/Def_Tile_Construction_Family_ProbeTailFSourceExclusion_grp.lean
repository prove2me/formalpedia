-- Prove2me | Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
-- name    : Tile_Construction_Family_ProbeTailFSourceExclusion_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:37:58.632558+00:00
-- url     : https://prove2.me/theorems/f89b8eff-5c12-4f75-a2e6-54fc72a20a53
-- title:
--   Family.ProbeTailFSourceExclusion and 22 more modules
-- statement:
--   Definition layer of 23 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Family.GateFibre2`, `Tile.Construction.Family.FRootLft`, `Tile.Construction.Family.FEdgeFree`, `Tile.Construction.Family.FOrientCore`, `Tile.Construction.Family.OwnedSource`, `Tile.Construction.Family.FReceivingCompat`, `Tile.Construction.Family.FamNativeCentre`, `Tile.Construction.Family.OwnedCore`, `Tile.Construction.Family.InstalledTdn`, `Tile.Construction.Family.ExemptWorld`, `Tile.Construction.Family.OwnedTdnCore`, `Tile.Construction.Family.OwnedSpecial`, `Tile.Construction.Family.GateClosed`, `Tile.Construction.Family.OwnedFrameZero`, `Tile.Construction.Family.OwnedFamCbp`, `Tile.Construction.Family.FNs`, `Tile.Construction.Family.OwnedFamGroupB`, `Tile.Construction.Family.OwnedFamGroupA`, `Tile.Construction.Family.ProbeTailFSourceTransport`, `Tile.Construction.Family.AlphabetPresenter`, `Tile.Construction.Family.OwnedBaseAt`, `Tile.Construction.Family.OwnedBaseRecv`, `Tile.Construction.Family.ProbeTailFSourceExclusion`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/GateFibre2.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FRootLft.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FEdgeFree.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FOrientCore.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedSource.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FReceivingCompat.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FamNativeCentre.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedCore.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/InstalledTdn.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/ExemptWorld.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedTdnCore.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedSpecial.lean and 11 more modules

import Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp
import Definitions.hex_37.hex_14.Def_Tile_Construction_Seed_ClosureZLabels_grp
import Definitions.hex_b0.hex_bd.Def_Tile_Construction_Family_FamNativeSelected2Even
import Definitions.hex_32.hex_3e.Def_Tile_Construction_Family_Owned
import Definitions.hex_75.hex_2b.Def_Tile_Construction_Passes_ChoiceTransport
import Definitions.hex_8b.hex_43.Def_Tile_Construction_Travel_TrvRouteAdmitted_grp

-- source: Tile.Construction.Family.GateFibre2
section

set_option autoImplicit false

namespace Tile.Construction.Family.GateFibre2

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Family.GateFibre (G)

/-- The target head as a character list. -/
def gStem : List Char := G.toList

/-- A literal stem `p` separates from the gate target. -/
def Sep (p : String) : Prop :=
  p.toList ≠ [] ∧ ¬ p.toList <+: gStem ∧ ¬ gStem <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep gStem G; infer_instance

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

/-- A separating literal stem in which no LFT1 renaming pattern can start. -/
def LftGood (p : String) : Prop :=
  Sep p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

instance (p : String) : Decidable (LftGood p) := by unfold LftGood; infer_instance

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end FLCZ10B

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced Pre)

/-- Codebook `Tile.Construction.Family.SelectSpelling.evenTemplates`: every class template is
`c43-r1-BF0:`-rooted. -/
def CbpEvenTemplates : Prop :=
  ∀ (i : Nat) (t : Nat × Bool × String), evenTemplates[i]? = some t → Pre "c43-r1-BF0:" t.2.2

/-- Codebook `Tile.Construction.Family.SelectSpelling.oddTemplates`. -/
def CbpOddTemplates : Prop :=
  ∀ (i : Nat) (t : Nat × Bool × String), oddTemplates[i]? = some t → Pre "c43-r1-BF0:" t.2.2

/-- Codebook `Tile.Construction.Family.SelectSpelling.evenPrivate`: every route-private entry is
CBP-native. -/
def CbpEvenPrivate : Prop := ∀ (i : Nat) (x : String), evenPrivate[i]? = some x → CBPNative x

/-- Codebook `Tile.Construction.Family.SelectSpelling.oddPrivate`. -/
def CbpOddPrivate : Prop := ∀ (i : Nat) (x : String), oddPrivate[i]? = some x → CBPNative x

end CBP

section Q6E

end Q6E

section Ret

open Tile.Construction.Return.SourceDecomposition

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Return.Generated (Label)

end Ret

section Assembly

open Tile.Construction.Return.Generated (Label)

end Assembly

end Tile.Construction.Family.GateFibre2



end

-- source: Tile.Construction.Family.FRootLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FRoot

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Seed.RootedNative (NoStartIn)

namespace FLft

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

/-- A literal with a separated stem in which no LFT1 renaming pattern can start. -/
abbrev LftGood (p : String) : Prop :=
  Pre p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

/-- An odd head: `h ++ "L"` has a separated stem and no renaming pattern starts inside `h`. -/
abbrev LHead (h : String) : Prop :=
  Pre (h ++ "L") ∧ NoStartIn h "LFT1.END.LFT1D" ∧ NoStartIn h "LFT1D"

/-- `ℓ` begins with a rename-stable stemmed literal, or it is an odd head followed by one of
the two names the pass renaming rewrites in place. -/
def LStem (ℓ : String) : Prop :=
  (∃ p rest, LftGood p ∧ ℓ = p ++ rest) ∨
    (∃ h rest, LHead h ∧ ℓ = h ++ ("LFT1.END.LFT1D" ++ rest)) ∨
    (∃ h rest, LHead h ∧ ℓ = h ++ ("LFT1D" ++ rest))

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLft

end Tile.Construction.Family.FRoot



end

-- source: Tile.Construction.Family.FEdgeFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

namespace FEdgeStructuralProof

/-- A head incompatible with the centre-port stem in either prefix direction. -/
def CentreSep (p : String) : Prop :=
  ¬ p.toList <+: edgeStem.toList ∧ ¬ edgeStem.toList <+: p.toList

instance (p : String) : Decidable (CentreSep p) := by
  unfold CentreSep
  infer_instance

/-- A literal centre-separating head followed by an arbitrary suffix. -/
def CentreStem (ℓ : String) : Prop :=
  ∃ p rest, CentreSep p ∧ ℓ = p ++ rest

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → CentreStem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

/-- A separating literal stem in which no LFT1 renaming pattern can start. -/
def LftGood (p : String) : Prop :=
  CentreSep p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

instance (p : String) : Decidable (LftGood p) := by unfold LftGood; infer_instance

/-- `ℓ` begins with a rename-stable separating literal stem. -/
def LStem (ℓ : String) : Prop := ∃ p rest, LftGood p ∧ ℓ = p ++ rest

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → CentreStem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L,
    TileStem m.2

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → CentreStem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → CentreStem l

end TdnStem

end FLCTdn

open Tile.Construction.Family.F0TaggedCore

end FEdgeStructuralProof

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

/-- `T` is oriented on `i` with respect to the receiving-direction relation `R`. -/
def OrientedBy (R : String → Direction 3 → Prop) (T : PhysicalTile 3 String) (i : Direction 3) :
    Prop :=
  (∀ L, T i = some L → R L i) ∧ ∀ e L, T e = some L → e ≠ i → R L e.opposite

/-- `R` gives at most one receiving direction per label. -/
def Functional (R : String → Direction 3 → Prop) : Prop :=
  ∀ L d d', R L d → R L d' → d = d'

/-- Every `R` label is frame-safe. -/
def Safe (R : String → Direction 3 → Prop) : Prop :=
  ∀ L d, R L d → FrameSafe L

end Tile.Construction.Family.FOrientCore



end

-- source: Tile.Construction.Family.OwnedSource
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Native.RotatedRef (FaceRel unitGlue)

open Tile.Construction.Passes.Choice (mapMoveR)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Transition (hasTail isTrigger step)

open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece patchedGuidePiece)

open Tile.Construction.Prefix.Tail (markerPiece)

open Tile.Construction.Prefix.Backwrite (backwritePiece)

open Tile.Construction.Prefix.OddFamily (stationFamily stringFamily)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

def occAtG (occ : Finset (Position 3)) (route : List (PhysicalMove 3 La)) (k : ℕ) :
    Finset (Position 3) :=
  occ ∪ ((route.take k).map Prod.fst).toFinset

def DomRouteG (route : List (PhysicalMove 3 La)) (u : PhysicalTile 3 La) : Prop :=
  ∃ k, ∃ hk : k + 1 < route.length, (route[k]).2 = u

def XRouteG (occ : Finset (Position 3)) (route : List (PhysicalMove 3 La))
    (u : PhysicalTile 3 La) (e : Direction 3) : Prop :=
  ∀ k (hk : k + 1 < route.length), (route[k]).2 = u → nbr (route[k]).1 e ∈ occAtG occ route k

/-- The owned law with an arbitrary target system `U` in place of the platform. -/
def OwnedU (U : System 3 Lb) (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ¬ X u e → ∀ x ∈ U.tileSet,
    x (σ e).opposite = f u (σ e) → (f u (σ e)).isSome → x ∈ S.tileSet.image f

end Generic

theorem lu_mem : readerTile true .head false .lu ∈ stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨.head, false, readerPos false .lu, ?_⟩
  simp [stationPiece, nativePiece, readerPiece]

/-- **The typed odd station system**: unit glue on the typed odd station stock. -/
def SL : System 3 Label :=
  Tile.Construction.Travel.TdnJ.oneTileSystem unitGlue stationFamily.stock
    (readerTile true .head false .lu) lu_mem

/-- The typed station route of a visited station. -/
abbrev piece (t : State × Bool × List Bool) : List (PhysicalMove 3 Label) :=
  stationPiece true t.1 t.2.1

/-- The entry blockers of the typed certificate. -/
abbrev pieceOcc (t : State × Bool × List Bool) (final : Bool) : Finset (Position 3) :=
  Tile.Construction.Prefix.ReaderSchedule.initialOccupied t.2.1 final

/-- The station before its fork. -/
def xsT (t : State × Bool × List Bool) : List (PhysicalMove 3 Label) :=
  nativePiece true t.1 t.2.1 ++
    (if hasTail t.1 then markerPiece true (step t.1 t.2.1).2 else []) ++
    (if isTrigger t.1 t.2.1 then backwritePiece else []) ++
    patchedGuidePiece true t.1 t.2.1

/-- The fork, the last template move. -/
def forkMove (t : State × Bool × List Bool) : PhysicalMove 3 Label :=
  (pos 31 1 0, forkTile true t.1 t.2.1)

/-- The spelling of moves. -/
abbrev spellMove : PhysicalMove 3 Label → PhysicalMove 3 String := mapMoveR id physicalSpell

/-- **The base-internal owned law on the station routes**: a Z10B source tile receiving a
station label across a face whose neighbour is not yet occupied (at every occurrence of the
tile in the route) is a spelled station tile. -/
def BaseOwned : Prop :=
  ∀ (t : State × Bool × List Bool) (final : Bool),
    OwnedU Sz SL physicalSpell id (DomRouteG (piece t)) (XRouteG (pieceOcc t final) (piece t))

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedSource



end

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

def AvoidsLV (s : String) : Prop :=
  'L' ∉ s.toList ∧ 'V' ∉ s.toList

instance (s : String) : Decidable (AvoidsLV s) := by
  unfold AvoidsLV
  infer_instance

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

def NoL (s : String) : Prop := 'L' ∉ s.toList

attribute [local irreducible] NoL

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

def Recv (L : String) (d : Direction 3) : Prop :=
  Tile.Construction.Travel.TrvLabelDir.RecvDir L d ∨
  Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL L d ∨
  Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d

end Tile.Construction.Family.FReceivingCompat



end

-- source: Tile.Construction.Family.FamNativeCentre
section

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.CommonRaceSourceDecoder (framedClaim)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

noncomputable section

/-- **The direction from the centre to the tip of side `s`**: the input face of the claim
role (`serial ym zp`) after its inner side rotation and the outer frame. -/
def tipDir (frame s : Fin 4) : Direction 3 :=
  Tile.Construction.Race.Race55Source.rot frame (Tile.Construction.Race.Race55Source.rot s
      Tile.Construction.Race.Race55Source.ym)

/-- **The installed claim of side `s`** (the RACE55 claim role in frame `frame`). -/
def claim (frame s : Fin 4) : Tile3 String := framedClaim frame s

/-- The side-`s` centre label, in frame `frame`. -/
def centreLabel (frame s : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label frame (Tile.Construction.Race.Race55Source.spell
      (s, .centre))

/-- **App. B C2, fibre form**: in the whole installed inventory, the only tile carrying the
side-`s` centre label on the face `tipDir frame s` is the claim of side `s`.  The reverse
inclusion is `claim_mem_fibre`.  Static, independent of the code data and of the world. -/
def TipFibre (frame : Fin 4) : Prop :=
  ∀ s : Side, Tile.Construction.Labels.Inventory.r5Inventory.fibre (tipDir frame s)
      (some (centreLabel frame s)) ⊆
    {claim frame s}

section Native

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

variable (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode) (frame : Fin 4)

end Native

end

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The v7g inventory (family names `Fam`). -/
abbrev Inv := Tile.Construction.Labels.Inventory.r5Inventory

/-- The installed (P5 seam-repaired) inventory;
`Tile.Construction.Platform.TileNumbering.platform.tileSet` is its stock. -/
abbrev InstInv := Tile.Construction.Platform.TileNumbering.installedInventory

variable {La : Type} [DecidableEq La]

/-- **The owned law restricted to the installed family `k`**: every tile of family `k`
presenting the label `f u (σ e)` of a domain tile `u` on the face opposite to a non-exempt
face is an image tile. -/
def FamOwned (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop) (k : Inv.Fam) : Prop :=
  ∀ u, Dom u → ∀ e, ¬ X u e → ∀ x ∈ (InstInv.family k).stock,
    x (σ e).opposite = f u (σ e) → (f u (σ e)).isSome → x ∈ S.tileSet.image f

/-- A family none of whose face labels lies in the namespace `Ns`. -/
def Free (Ns : String → Prop) (F : Family String) : Prop :=
  ∀ x ∈ F.stock, ∀ d ℓ, x d = some ℓ → ¬ Ns ℓ

/-- The source presents only labels of `Ns` on the non-exempt faces of its domain. -/
def Presents (Ns : String → Prop) (f : PhysicalTile 3 La → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ¬ X u e → ∀ ℓ, f u (σ e) = some ℓ → Ns ℓ

/-- The namespace of the literal heads `H`: labels beginning with one of them. -/
def HeadIn (H : List String) (ℓ : String) : Prop := ∃ h ∈ H, h.toList <+: ℓ.toList

/-- A literal stem `p` separates from every head of `H`: prefix-incomparable with each. -/
def Sep (p : String) (H : List String) : Prop :=
  ∀ h ∈ H, ¬ p.toList <+: h.toList ∧ ¬ h.toList <+: p.toList

instance (p : String) (H : List String) : Decidable (Sep p H) := by
  unfold Sep; infer_instance

/-- `ℓ` begins with one of the literal stems `P`. -/
def StemIn (P : List String) (ℓ : String) : Prop := ∃ p ∈ P, ∃ rest, ℓ = p ++ rest

/-- **A stem grammar of a family**: every non-blank face label begins with one of the literal
stems `P`.  Proved from the generator, never from the stock. -/
def StemGrammar (P : List String) (F : Family String) : Prop :=
  ∀ x ∈ F.stock, ∀ d ℓ, x d = some ℓ → StemIn P ℓ

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.InstalledTdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.InstalledTdn

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

/-- The native stock: the platform tile set after the six-key seam repair. -/
abbrev NativeStock : Finset (PhysicalTile 3 String) :=
  Tile.Construction.Platform.TileNumbering.platform.tileSet

end

end Tile.Construction.Family.InstalledTdn



end

-- source: Tile.Construction.Family.ExemptWorld
section

set_option autoImplicit false

namespace Tile.Construction.Family.ExemptWorld

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.Construction.Probe.SpellFaithful3

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Local

section Native

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **`Owned` in fibre form off the exempt faces**: every platform tile in the opposite-face
fibre of a non-exempt family face is an image tile. -/
def OwnedX (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ¬ X u e → ∀ x ∈ Tile.Construction.Platform.TileNumbering.platform.tileSet,
    x (σ e).opposite = f u (σ e) → (f u (σ e)).isSome → x ∈ S.tileSet.image f

open Tile.Construction.Passes.Tdn.StructJ (globSys t0Tile entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (routeSys mem_stockR)

end Native

end Tile.Construction.Family.ExemptWorld



end

-- source: Tile.Construction.Family.OwnedTdnCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)

open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

abbrev Inv := Tile.Construction.Labels.Inventory.r5Inventory

/-- The installed (P5 seam-repaired) inventory: the family names of `Inv`, each family mapped by
`seamRepairAll` (`Tile.Construction.Family.ExemptWorld.mem_installed_family_cases`). -/
abbrev InstInv := Tile.Construction.Platform.TileNumbering.installedInventory

end Tile.Construction.Family.OwnedTdnCore



end

-- source: Tile.Construction.Family.OwnedSpecial
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpecial

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp zm)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedSplit

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Model.ServiceInstallLayout (opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- The even landing heads. -/
def lnE : String := "c43-r1-north[north17[base,ln[e,e:kQ6SER."

def loE : String := "c43-r1-north[north17[base,lo[e,e:kQ6SER."

end Tile.Construction.Family.OwnedSpecial



end

-- source: Tile.Construction.Family.GateClosed
section

set_option autoImplicit false

namespace Tile.Construction.Family.GateClosed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

def gateIndex (s : Fin 4) : Fin 4 :=
  Tile.Construction.Seed.MacroSeedLane.sideIdx ((2 : Fin 4) + s)

def gateLabel (s : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2)
    (Tile.Construction.Frames.FrozenBgate.bfLaunch
      (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2))

def gateHeader (s : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Native.SelectClassifier.renderSelect (gateIndex s) false
    ((Tile.Construction.Family.FamNativeSelected2.evenTable (gateIndex s)).base.data.luTile
      (Tile.Construction.Family.FamNativeSelected2.evenTable (gateIndex s)).selS)

end Tile.Construction.Family.GateClosed



end

-- source: Tile.Construction.Family.OwnedFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrameZero

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- The fine heads of the odd Q6SER station labels: role, parity `o`, name `Q6SER.` (the north
ports also wrapped in `z9-down[z9-down[`), the guide, reset-start, double-store, seal-mark and
backwrite labels of parity `o`. -/
def oddHeads : List String :=
  ["c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   "c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "c43-r1-Q6SER[entry-route]",
   "c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[guide,o,Q6SER.",
   "c43-r1-guide-fork[o,Q6SER.",
   "c43-r1-reset-start[o,Q6SER-complete]",
   "c43-r1-reset-start[o,dormant-Q6SER.",
   "c43-r1-Q6SER-double-in[o,Q6SER.",
   "c43-r1-Q6SER-double-out[o,Q6SER.",
   "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
   "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
   "c43-r1-Q6SER[backwrite,o,",
   "c43-r1-edge[Q6SER,backwrite,o,"]

/-- **The namespace fact of the odd stations**: every label of every odd station tile begins
with a fine odd head. -/
def OddPresents : Prop :=
  ∀ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
    (q, a) ∈ stationPiece true s b → ∀ (e : Direction 3) (l : Label), a e = some l →
      HeadIn oddHeads (labelSpell l)

/-- No typed Q6SER label spelling contains the frame delimiter `@` (Z2, `the source analysis`; its
candidate proof projects string literals and times out in 4.33). -/
def OddNoAt : Prop := ∀ l : Label, '@' ∉ (labelSpell l).toList

instance (H : List String) (ℓ : String) : Decidable (HeadIn H ℓ) := by
  unfold HeadIn; infer_instance

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedFrameZero



end

-- source: Tile.Construction.Family.OwnedFamCbp
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamCbp

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

/-- Stems of the CBP labels. -/
def cbpStems : List String :=
  ["c43-r1-B", "c43-r1-F", "c43-r1-north[north17[base,lo[o,o:kLFT1.H,3]]]",
   "c43-r1-north[north17[base,lo[e,e:kLFT1.H,3]]]", "~CBP-invalid:"]

abbrev SC (l : String) : Prop := StemIn cbpStems l

end Tile.Construction.Family.OwnedFamCbp



end

-- source: Tile.Construction.Family.FNs
section

set_option autoImplicit false

namespace Tile.Construction.Family.FNs

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Delay.DepositRepairStock

/-- The FUP namespace. -/
abbrev HU : List String := ["c43-r1-FUP"]

/-- The FAN namespace. -/
abbrev HA : List String := ["c43-r1-FAN"]

/-- Both. -/
abbrev H2 : List String := ["c43-r1-FUP", "c43-r1-FAN"]

/-- The three families that may carry an `H2` label. -/
def Owner : Fam → Prop
  | .fup _ | .fan _ | .cbp _ => True
  | _ => False

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

/-- The fine FAN stems. -/
def fanFine : List String := ["c43-r1-FAN", "c43-r1-B"]

end Fan

section Cbp

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative

/-- The fine CBP stems. -/
def cbpFine : List String :=
  ["c43-r1-B", "c43-r1-FUP", "c43-r1-north[north17[base,lo[o,o:kLFT1.H,3]]]",
   "c43-r1-north[north17[base,lo[e,e:kLFT1.H,3]]]", "~CBP-invalid:"]

abbrev SF (l : String) : Prop := StemIn cbpFine l

end Cbp

section Star

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

end Star

attribute [local irreducible] E N starInventory Tile.Construction.Family.Inventory.stock

end Tile.Construction.Family.FNs



end

-- source: Tile.Construction.Family.OwnedFamGroupB
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Seed

open Tile.Construction.Family.Seed

/-- Stems of the seed family: bonds, the DRP launch, the TDN12 launch. -/
def seedStems : List String :=
  ["SEED:", "c43-r1-DRP:north[north17[base,lo[e,e:kDRP.c,3]]]",
   "c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]"]

abbrev SS (l : String) : Prop := StemIn seedStems l

end Seed

/-- Fine stems of the RACE55 base labels. -/
def race55Stems : List String :=
  ["c43-r1-guide-fork[o,PROBE6.", "c43-r1-guide-fork[e,PROBE6.",
   "c43-r1-reset-start[o,terminal]", "c43-r1-reset-start[e,terminal]",
   "c43-r1-north[north17[base,lo[o,o:kPROBE6.", "c43-r1-north[north17[base,lo[e,e:kPROBE6.",
   "c43-r1-edge[R5-apex39,", "c43-r1-R5-centre-port[]", "c43-r1-win-climb[in]",
   "c43-r1-ret["]

section Stitch

open Tile.Construction.Prefix.Stitch

/-- Fine stems of the Q6E stitch labels. -/
def stitchStems : List String :=
  ["c43-r1-reset-start[e,Q6SER-complete]", "c43-r1-Q6SER-working-reset-even[",
   "c43-r1-Q6SER-direct-return-even[", "c43-r1-Q6RET-even[", "c43-r1-Q6SEAL-even["]

abbrev ST (l : String) : Prop := StemIn stitchStems l

end Stitch

end Tile.Construction.Family.OwnedFamGroupB



end

-- source: Tile.Construction.Family.OwnedFamGroupA
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

/-- Generator form of a stem grammar of the v7g family `k`. -/
abbrev Gen (P : List String) (k : Fam) : Prop :=
  (r5Inventory.family k).FaceLabelsIn (fun _ l => StemIn P l)

/-- Stems of the ordinary gates: the RET input key and the BF launch. -/
def gateStems : List String := ["c43-r1-RET:ret[D,gate]", "c43-r1-BF"]

/-- Stems of the side gates: the side-tagged input, then the ordinary gate stems. -/
def gateSideStems : List String := "c43-r1-ret[D,gate]#side" :: gateStems

def cdprimeStems : List String := ["c43-r1-RET:"]

def legStems : List String := ["c43-word-"]

def fupStems : List String := ["c43-r1-F"]

def fanStems : List String := ["c43-r1-F", "c43-r1-B"]

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

def originTagStems : List String := ["WRITER_ORIGIN_E:"]

/-- Stems of the seal tile: its two literal source labels. -/
def originSealStems : List String :=
  ["c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]",
   "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]"]

/-- Stems of the four literal origin gates. -/
def originGateStems : List String := ["WRITER_ORIGIN_E:", "c43-r1-BF"]

end Tile.Construction.Family.OwnedFamGroupA



end

-- source: Tile.Construction.Family.ProbeTailFSourceTransport
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (Sep HeadIn)

open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- A literal prefix excludes all query heads even after appending a frame suffix. -/
def SepStem (H : List String) (s : String) : Prop :=
  ∃ pre rest, Sep pre H ∧ s = pre ++ rest

end Tile.Construction.Family.ProbeTailFSourceTransport



end

-- source: Tile.Construction.Family.AlphabetPresenter
section

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel NoStartIn)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

/-- The four literal heads of `ZLabel`. -/
def zStems : List String :=
  ["SEED:", "c43-r1-DRP:", Tile.Construction.Family.SeedFrozenRoots.tdnLaunch,
      Tile.Construction.Labels.DRPString.portLabel]

/-- A literal stem **separates from `ZLabel`**: it is prefix-incomparable with each of the
four literals of `zStems`. -/
def ZSep (p : String) : Prop :=
  ∀ q ∈ zStems, ¬ q.toList <+: p.toList ∧ ¬ p.toList <+: q.toList

instance (p : String) : Decidable (ZSep p) := by unfold ZSep; infer_instance

/-- `ℓ` begins with a `ZSep` literal stem. -/
def ZStem (ℓ : String) : Prop := ∃ p rest, ZSep p ∧ ℓ = p ++ rest

/-- No face of any generator of `F` carries a `ZLabel`. -/
def NoZFace (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => ¬ ZLabel ℓ)

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft)

end CBP

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

/-- A literal stem `p` separates from the Q6SER port: `p` and `portLabel` are prefix
-incomparable. -/
def Sep (p : String) : Prop :=
  ¬ p.toList <+: Tile.Construction.Labels.DRPString.portLabel.toList ∧ ¬ Tile.Construction.Labels.DRPString.portLabel.toList <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep; infer_instance

/-- `ℓ` begins with a literal stem separated from `portLabel`. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

section Lo

end Lo

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

/-- A separating literal stem in which no LFT1 renaming pattern can start. -/
def LftGood (p : String) : Prop :=
  Sep p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

instance (p : String) : Decidable (LftGood p) := by unfold LftGood; infer_instance

/-- The odd-parity `lo` head, which agrees with `portLabel` up to the state name. -/
def lftOddHead : String := "c43-r1-north[north17[base,lo[o,o:k"

/-- `ℓ` begins with a rename-stable separating literal stem, or it is an odd `lo` port of
the final state `LFT1.END.LFT1D` (the one state name the pass renaming rewrites in place;
its separating letter `L` is where the renaming pattern starts). -/
def LStem (ℓ : String) : Prop :=
  (∃ p rest, LftGood p ∧ ℓ = p ++ rest) ∨
    ∃ rest, ℓ = lftOddHead ++ ("LFT1.END." ++ ("LFT1D" ++ rest))

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

/-- Every present face **other than `+z`** carries a separated label: the route head's
final `+z` launch is `nextLaunch j p`, which is `q6serLaunch (!p)` on pass twelve. -/
def TSz (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → e ≠ zp → Stem l

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

/-- The per-component facts the `.f` `−z` field is assembled from: four components are
separated on every face, TDN on every face but `+z`. -/
structure FComponentStems : Prop where
  trv : Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
  delay : Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
    (fun _ a => Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1)
  lft : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
  tdm : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
  tdn : Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
    (fun e ℓ => e ≠ Tile.Checker.TreeStock.zp → Stem ℓ)

end F

end NP

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Seed.RootedNative (seedClosure)

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

/-- A literal stem **separates from `tdnLaunch`**: the two are prefix-incomparable. -/
def TSep (p : String) : Prop :=
  ¬ Tile.Construction.Family.SeedFrozenRoots.tdnLaunch.toList <+: p.toList ∧ ¬ p.toList <+:
      Tile.Construction.Family.SeedFrozenRoots.tdnLaunch.toList

instance (p : String) : Decidable (TSep p) := by unfold TSep; infer_instance

/-- `ℓ` literally begins with `P` (local copy of the census `Pre`). -/
def Pre (P ℓ : String) : Prop := ∃ rest, ℓ = P ++ rest

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end Z10BT

/-- **The codebook certificate for `.q6e`** (not proved here): every entry of the
generated Q6E codebook begins with a `ZSep` stem, or is the lookup default `""`. -/
def Q6ECodebookZStem : Prop :=
  ∀ k : Nat, ZStem (Tile.Construction.Prefix.EvenLabelData.labelAt k) ∨
      Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

end Tile.Construction.Family.AlphabetPresenter



end

-- source: Tile.Construction.Family.OwnedBaseAt
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAt

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- **The weak base fact**: a Z10B source label under an odd-Q6SER head contains no `@`. -/
def BaseOddNoAt : Prop :=
  ∀ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock, ∀ (d : Direction 3) (ℓ : String),
    y d = some ℓ → Tile.Construction.Family.OwnedCore.HeadIn
        Tile.Construction.Family.OwnedFrameZero.oddHeads ℓ → '@' ∉ ℓ.toList

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedBaseAt



end

-- source: Tile.Construction.Family.OwnedBaseRecv
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseRecv

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned (Sz)

open Tile.Construction.Family.OwnedFrameZero (oddHeads)

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

noncomputable section

section NoRes

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.Backwrite (backwritePiece backwriteTile)

/-- No face carries a `resetStart` label. -/
def NoRes (t : PhysicalTile 3 Label) : Prop :=
  ∀ e l, t e = some l → ∀ p k, l ≠ .resetStart p k

end NoRes

/-- A face label of a non-station component: under a fine odd head it is one of the two
shared literals. -/
def Rcv (ℓ : String) : Prop :=
  HeadIn oddHeads ℓ → ℓ = Tile.Construction.Prefix.WorkingReset.resetEntry ∨ ℓ =
      Tile.Construction.Labels.DRPString.portLabel

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end

end Tile.Construction.Family.OwnedBaseRecv



end

-- source: Tile.Construction.Family.ProbeTailFSourceExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Family.ProbeTailFSourceTransport (SepStem)

open Tile.Construction.Family.ProbeTailOwnStrings (Unframed lastChar)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- A source spelling excluded from every framed closed query in the head class. -/
def SourceOK (H : List String) (s : String) : Prop :=
  SepStem H s ∨ (Unframed s ∧ ¬ Closed s)

end Tile.Construction.Family.ProbeTailFSourceExclusion



end



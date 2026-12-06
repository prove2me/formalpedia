-- Prove2me | Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
-- name    : Tile_Construction_Orientation_Projection_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:03:28.606098+00:00
-- url     : https://prove2.me/theorems/418a40e4-1b43-5895-ba42-bda665139a65
-- title:
--   Orientation.Projection and 26 more modules
-- statement:
--   Definition layer of 27 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Orientation.SelectHeadSeparation`, `Tile.Construction.Orientation.Gates`, `Tile.Construction.Orientation.SelectKeyedPortInverse`, `Tile.Construction.Orientation.SelectKeyedTail`, `Tile.Construction.Orientation.OddReset`, `Tile.Construction.Orientation.Retention`, `Tile.Construction.Orientation.Heads`, `Tile.Construction.Orientation.SelectKeyedFibre`, `Tile.Construction.Orientation.StationPort`, `Tile.Construction.Orientation.GateContacts`, `Tile.Construction.Orientation.SelectKeyedRoles`, `Tile.Construction.Orientation.SelectKeyedClassifier`, `Tile.Construction.Orientation.SelectOccurrence`, `Tile.Construction.Orientation.OddCore`, `Tile.Construction.Orientation.SelectBFReceiver`, `Tile.Construction.Orientation.SelectExtras`, `Tile.Construction.Orientation.SelectKeyedLaunch`, `Tile.Construction.Orientation.Lft`, `Tile.Construction.Orientation.EvenSplice`, `Tile.Construction.Orientation.DelayIdleTerminal`, `Tile.Construction.Orientation.SelectOddExtras`, `Tile.Construction.Orientation.SelectHeadBoundary`, `Tile.Construction.Orientation.Prefixe`, `Tile.Construction.Orientation.DelayRetained`, `Tile.Construction.Orientation.Cone`, `Tile.Construction.Orientation.Head`, `Tile.Construction.Orientation.Projection`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Passes_Lift_LftCopyGrammar_lftFamily_oriented`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectHeadSeparation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Gates.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectKeyedPortInverse.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectKeyedTail.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/OddReset.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Retention.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Heads.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectKeyedFibre.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/StationPort.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/GateContacts.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectKeyedRoles.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectKeyedClassifier.lean and 15 more modules

import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
import Definitions.hex_9a.hex_8b.Def_Tile_Construction_Prefix_PeriodicReturnContact
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_12.hex_63.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_lftFamily_oriented
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff
import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp

-- source: Tile.Construction.Orientation.SelectHeadSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeadSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.Fibres

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- The exact key text in the four arity-zero even templates. -/
def outputKey (c : Fin 4) : String :=
  match c with
  | 0 => "ALIGN"
  | 1 => "FUP"
  | 2 => "PACE"
  | 3 => "bterm"

/-- Exact character fields of entries 0 through 3 of Tile.Construction.Select.SpellInj.injTbl. -/
def outputChars (c : Fin 4) : List Char :=
  match c with
  | 0 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'A', 'L',
      'I', 'G', 'N']
  | 1 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'F', 'U',
      'P']
  | 2 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'P', 'A',
      'C', 'E']
  | 3 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'b', 't',
      'e', 'r', 'm']

end Tile.Construction.Orientation.SelectHeadSeparation



end

-- source: Tile.Construction.Orientation.Gates
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Gates

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

def input (turn : Fin 4) : Direction 3 :=
  (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val)) yp

end Tile.Construction.Orientation.Gates



end

-- source: Tile.Construction.Orientation.SelectKeyedPortInverse
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedPortInverse

open Tile.Construction.Family.SelectKeyedRoute (Key Port Phase spell stem launchSpell parityName phaseName keyName)

/-- Read a fixed character position; this never parses an index field. -/
def prefixChar : List Char → Nat → Char
  | [], _ => '#'
  | c :: _, 0 => c
  | _ :: cs, n + 1 => prefixChar cs n

/-- Constructor discrimination uses only positions 0, 5 and 6 of the
literal `edge[...]` / `reset-...` prefix. The default is unused for regular
source stems. This is a local proof function, not a spelling premise. -/
def readTag (cs : List Char) : Nat :=
  if prefixChar cs 0 = 'e' then
    if prefixChar cs 5 = 't' then 0
    else if prefixChar cs 5 = 'l' then 3
    else if prefixChar cs 5 = 'w' then 5
    else if prefixChar cs 5 = 'h' then 8
    else 9
  else
    if prefixChar cs 6 = 't' then 1
    else if prefixChar cs 6 = 'l' then 2
    else if prefixChar cs 6 = 'w' then 4
    else if prefixChar cs 6 = 'a' then 6
    else if prefixChar cs 6 = 'u' then 7
    else 9

def portTag : Port → Nat
  | .tailEdge _ => 0
  | .tailFork => 1
  | .resetLower _ => 2
  | .lowerEdge _ _ => 3
  | .resetWestIn => 4
  | .westEdge _ => 5
  | .resetArrive => 6
  | .resetUpper => 7
  | .headEdge _ => 8
  | .launch => 9

end Tile.Construction.Orientation.SelectKeyedPortInverse



end

-- source: Tile.Construction.Orientation.SelectKeyedTail
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.SelExhaustion (σk σk_symm)

namespace KR

abbrev Role := Tile.Construction.Family.SelectKeyedRoute.Role

end KR

end Tile.Construction.Orientation.SelectKeyedTail



end

-- source: Tile.Construction.Orientation.OddReset
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OddReset

open Tile.ATAM Tile.Geometry

open Tile.Checker

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling

def stationNodeOK {i : Nat} (d : Template true i) : Bool :=
  match d with
  | .nonStore _ _ .edge body =>
      decide (i < 4) ||
        decide ("dge[guide,o,".toList <+: body.toList)
  | .nonStore _ _ .reset body =>
      decide (body = "eset-start[o,{0}]")
  | _ => true

def stationTreeOK :
    {lo n : Nat} → LocatedTree (Template true) lo n → Bool
  | _, _, .leaf _ => true
  | _, _, .node l d r =>
      stationTreeOK l && stationNodeOK d && stationTreeOK r

def sideBase (k : Fin 4) : String :=
  "c43-r1-" ++ ("BF" ++ toString k.val)

open Tile.Construction.Family.SelectKeyedRoute (parityName phaseName keyName)

def GoodFace (f : Face) : Prop :=
  ∀ c (v : List Sel), f = some (c, v) → 4 ≤ c

def GoodKind (κ : Kind) : Prop :=
  GoodFace κ.fxm ∧ GoodFace κ.fxp ∧
  GoodFace κ.fym ∧ GoodFace κ.fyp ∧
  GoodFace κ.fzm ∧ GoodFace κ.fzp

def StationHeads (t : String) : Prop :=
  (∃ R, t = "c43-r1-BF0:edge[guide,o," ++ R) ∨
  (∃ R, t = "c43-r1-BF0:g" ++ R) ∨
  (∃ R, t = "c43-r1-BF0:north[" ++ R) ∨
  (∃ R, t = "c43-r1-BF0:reset-start[o," ++ R)

def stationPrefix : List String :=
  [":edge[guide,o,", ":g", ":north[", ":reset-start[o,"]

def routeHead : Tile.Construction.Family.SelectKeyedRoute.Port → String
  | .tailEdge _     => ":edge[tail,"
  | .tailFork       => ":reset-tail-fork["
  | .resetLower _   => ":reset-lower["
  | .lowerEdge _ _  => ":edge[lower,"
  | .resetWestIn    => ":reset-west-in["
  | .westEdge _     => ":edge[west,"
  | .resetArrive    => ":reset-arrive["
  | .resetUpper     => ":reset-upper["
  | .headEdge _     => ":edge[head,"
  | .launch         => ""

end Tile.Construction.Orientation.OddReset



end

-- source: Tile.Construction.Orientation.Retention
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Retention

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E

/-- The smallest source constructors now have unconditional actual-U* roles.
Their contact obligation is intentionally not bundled into this datatype. -/
inductive Source where
  | gate (turn : Fin 4)
  | side (side turn : Fin 4)

def sourcePhysical : Source → PhysicalTile 3 String
  | .gate turn => Tile.Construction.Frames.FrozenBgate.frameKey turn
  | .side side turn => Tile.Construction.Frames.FrozenBgateSides.key side turn

def sourcePred : Source → Direction 3
  | .gate turn => Tile.Construction.Orientation.Gates.input turn
  | .side side turn => Tile.Construction.Frames.FrozenBgateSides.inputDir side turn

end Tile.Construction.Orientation.Retention



end

-- source: Tile.Construction.Orientation.Heads
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Heads

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

/-- The original Q6D HEAD LU, with the even incoming face restored. -/
def base (parity : Bool) : PhysicalTile 3 String :=
  physicalSpell (Tile.Construction.Prefix.Decrement.reader parity false)

def inputLabel (parity : Bool) : String :=
  labelSpell (.north (.lo parity .head 3))

def outputLabel (parity : Bool) : String :=
  labelSpell (.north (.ln parity .head 0))

def output (turn : Fin 4) : Direction 3 :=
  (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val)) xp

end Tile.Construction.Orientation.Heads



end

-- source: Tile.Construction.Orientation.SelectKeyedFibre
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Select.Select (Label PTile)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Fibres

open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows

/-- The actual keyed supplement renderer, with the installed CBP frame. -/
def renderKeyed (k : Fin 4) (idx : Tile.Construction.Family.SelectKeyedRoute.Index) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
    (Tile.Construction.Family.SelectKeyedRoute.sourceTile k idx)

/-- Every retained keyed constructor is an actual installed owning-family
member. This follows from the family constructors rather than enumeration. -/
theorem keyed_owning (k : Fin 4) (idx : Tile.Construction.Family.SelectKeyedRoute.Index) :
    renderKeyed k idx ∈ (Tile.Construction.Family.Select.physicalFamily k).stock := by
  rw [Tile.Construction.Family.Select.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨Tile.Construction.Family.SelectKeyedRoute.sourceTile k idx, ?_, rfl⟩
  rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_right
  exact Tile.Construction.Family.Family.mem_stock.mpr ⟨idx, rfl⟩

end Tile.Construction.Orientation.SelectKeyedFibre



end

-- source: Tile.Construction.Orientation.StationPort
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.StationPort

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The typed HEAD launch: the port label before spelling and frame. -/
abbrev P : Label := .north (.lo true .head 3)

/-- Occurrence `m` of `route s b` is the cell `Rⱼ`, with output `inDir .head false j`. -/
def Inv (s : State) (b : Bool) (m j : ℕ) : Prop :=
  ∃ (hm : m + 1 < (route s b).length) (hj : j < (route .head false).length),
    ((route s b)[m]'(Nat.lt_of_succ_lt hm)).2 = ((route .head false)[j]'hj).2 ∧ outDir s b m =
        inDir .head false j

end Tile.Construction.Orientation.StationPort



end

-- source: Tile.Construction.Orientation.GateContacts
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.GateContacts

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

def launchLabel (turn : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label turn (Tile.Construction.Frames.FrozenBgate.bfLaunch turn)

/-- The actual installed even SELECT LU, including the source BF index and
its registered physical recipe frame. -/
def header (turn : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Native.SelectClassifier.renderSelect
      (Tile.Construction.Seed.MacroSeedLane.sideIdx turn) false
    ((Tile.Construction.Family.FamNativeSelected2.evenTable
        (Tile.Construction.Seed.MacroSeedLane.sideIdx turn)).base.data.luTile
      (Tile.Construction.Family.FamNativeSelected2.evenTable
          (Tile.Construction.Seed.MacroSeedLane.sideIdx turn)).selS)

def childPred (_turn : Fin 4) : Direction 3 := zm

end Tile.Construction.Orientation.GateContacts



end

-- source: Tile.Construction.Orientation.SelectKeyedRoles
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedRoles

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

open Tile.Construction.Orientation.SelectKeyedFibre

open Tile.Construction.Passes.Out.BtermLiftJ (RT recvR inDir tileOf recv_face)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF bfStem)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

/-- The actual incoming port of each source role. The serial cases reuse
exactly the source constructor's initial-or-preceding endpoint. -/
def inputPort : Role → Port
  | .tailRest i => .tailEdge i
  | .tailFork => .tailFork
  | .lower ph i => (incoming (lowerStep ph) (Port.lowerEdge ph)
      (zp, .resetLower ph) i).2
  | .west i => (incoming (fun _ => xm) Port.westEdge
      (xp, .resetWestIn) i).2
  | .middleFork => .resetArrive
  | .head i => (incoming headStep Port.headEdge (zm, .resetUpper) i).2

/-- Every actual Role is the designated source receiver of its input port.
Only the zero/successor distinction is used for an arbitrary path index. -/
theorem recv_inputPort (r : Role) : recvR (inputPort r) = RT.role r := by
  cases r with
  | tailRest i | tailFork | middleFork => rfl
  | lower ph i =>
      simp only [inputPort, incoming]
      split_ifs with hz
      · have hi : i = 0 := Fin.ext hz
        subst i
        rfl
      · have hi : (⟨i.val - 1, by omega⟩ : Fin 46).succ = i := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        exact congrArg (fun j : Fin 47 => RT.role (.lower ph j)) hi
  | west i =>
      simp only [inputPort, incoming]
      split_ifs with hz
      · have hi : i = 0 := Fin.ext hz
        subst i
        rfl
      · have hi : (⟨i.val - 1, by omega⟩ : Fin 29).succ = i := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        exact congrArg (fun j : Fin 30 => RT.role (.west j)) hi
  | head i =>
      simp only [inputPort, incoming]
      split_ifs with hz
      · have hi : i = 0 := Fin.ext hz
        subst i
        rfl
      · have hi : (⟨i.val - 1, by omega⟩ : Fin 50).succ = i := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        exact congrArg (fun j : Fin 51 => RT.role (.head j)) hi

/-- The consumer launch is an output interface, never a keyed Role input. -/
theorem inputPort_ne_launch (r : Role) : inputPort r ≠ .launch := by
  intro h
  have hr := recv_inputPort r
  rw [h] at hr
  cases hr

/-- Actual nonblank native source input, uniformly over all six constructors. -/
theorem source_input (r : Role) :
    sourceFaces r (inDir (inputPort r)) = some (inputPort r) := by
  have h := recv_face (inputPort r)
  rw [recv_inputPort] at h
  exact h

/-- Native physical predecessor after the installed frame permutation. -/
def pred (k : Fin 4) (idx : Index) : Direction 3 :=
  σk k (inDir (inputPort idx.role))

def inputLabel (k : Fin 4) (idx : Index) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
    (spell k idx.parity idx.key (inputPort idx.role))

theorem input_face (k : Fin 4) (idx : Index) :
    renderKeyed k idx (pred k idx) = some (inputLabel k idx) := by
  rw [renderKeyed, pred, Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  change ((sourceFaces idx.role (inDir (inputPort idx.role))).map
    (spell k idx.parity idx.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) =
        some (inputLabel k idx)
  rw [source_input] <;> rfl

/-- Direct constructor spelling, without H0 or a station-label certificate. -/
theorem nonlaunch_digitBF (k : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (hp : p ≠ .launch) : DigitBF k (spell k parity key p) := by
  refine ⟨":" ++ stem parity p ++ "#" ++ keyName key, ?_⟩
  cases p
  case launch => exact False.elim (hp rfl)
  all_goals
    simp only [spell, bfStem, Tile.Construction.Seed.RootedNative.str_toString,
      String.append_assoc] <;> rfl

theorem input_digitBF (k : Fin 4) (idx : Index) :
    DigitBF k (inputLabel k idx) := by
  change DigitBF k (spell k idx.parity idx.key (inputPort idx.role) ++
    Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k))
  exact (nonlaunch_digitBF k idx.parity idx.key _ (inputPort_ne_launch idx.role)).append _

/-- Every constructor is actually installed in the original R5 inventory. -/
theorem member_U0 (k : Fin 4) (idx : Index) :
    renderKeyed k idx ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.cbp k, keyed_owning k idx⟩

/-- Uniformly includes the two three-face forks: no P5-deleted tile can
carry this actual BF input. The old namespace theorem is reused unchanged. -/
theorem not_delete6 (k : Fin 4) (idx : Index) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 (renderKeyed k idx) := by
  intro hd
  obtain ⟨j, parity, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have hf := input_face k idx
  rw [he] at hf
  have hb : Tile.Construction.FrameZero.ApexSeamRepair.bfChars <+: (inputLabel k idx).toList := by
    have hstem : bfStem.toList = Tile.Construction.FrameZero.ApexSeamRepair.bfChars := rfl
    rw [← hstem]
    exact (input_digitBF k idx).BFNs
  exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j parity _ _ hf hb

theorem member_U5 (k : Fin 4) (idx : Index) :
    renderKeyed k idx ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨member_U0 k idx, not_delete6 k idx⟩)

end Tile.Construction.Orientation.SelectKeyedRoles



end

-- source: Tile.Construction.Orientation.SelectKeyedClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedClassifier

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Label PTile)

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

def queryLabel (k : Fin 4) (parity : Bool) (key : Key) (p : Port) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
    (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p)

/-- Exact full-tile provenance of all four actual inventory alternatives. -/
def Receiver (k : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (e : Direction 3) (u : PhysicalTile 3 String) : Prop :=
  (∃ s ∈ (Tile.Construction.Family.Select.evenData k).stock, ∃ l : Label,
    s e.opposite = some l ∧
    Tile.Construction.Family.SelectSpelling.spell k (false, l) =
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ∧
    u = renderSelect k false s) ∨
  (∃ s ∈ (Tile.Construction.Family.Select.oddData k).elbow.stock, ∃ l : Label,
    s e.opposite = some l ∧
    Tile.Construction.Family.SelectSpelling.spell k (true, l) =
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ∧
    u = renderSelect k true s) ∨
  (∃ (idx : Index) (q : Port),
    Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e.opposite = some q ∧
    Tile.Construction.Family.SelectKeyedRoute.spell k idx.parity idx.key q =
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ∧
    u = renderKeyed k idx) ∨
  (∃ f : Tile.Construction.Labels.Inventory.Fam, (∀ s, f ≠ .cbp s) ∧
    u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock ∧
    Tile.Construction.Labels.BFNamespaceCensus.ForeignBF (σk k e).opposite
        (queryLabel k parity key p))

end Tile.Construction.Orientation.SelectKeyedClassifier



end

-- source: Tile.Construction.Orientation.SelectOccurrence
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOccurrence

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- An actual source occurrence, retaining both row and shape index. -/
structure Occurrence (D : Data) where
  row : Row
  row_mem : row ∈ D.rows
  index : Nat
  slot : Slot
  slot_at : (D.slots row.b row.bp)[index]? = some slot

namespace Occurrence

variable {D : Data}

/-- The finite source state of this actual transition row. -/
def state (o : Occurrence D) : Fin D.n :=
  ⟨o.row.s, ((D.mem_rows o.row).mp o.row_mem).1⟩

def sourceTile (o : Occurrence D) : PTile := D.tile o.slot.2.1 o.row

/-- At positive indices the default is unreachable; slot_at proves the
preceding index is in range. Keeping getD avoids a dependent direction term. -/
def previous (o : Occurrence D) : Slot :=
  (D.slots o.row.b o.row.bp).getD (o.index - 1) o.slot

def sourcePred (o : Occurrence D) : Direction 3 :=
  if o.index = 0 then zm else (routeDirection o.previous.1 o.slot.1).opposite

theorem index_lt (o : Occurrence D) :
    o.index < (D.slots o.row.b o.row.bp).length :=
  (List.getElem?_eq_some_iff.mp o.slot_at).1

end Occurrence

/-- The actual installed even source leaf, indexed by the four CBP sides. -/
abbrev EvenOccurrence (k : Fin 4) := Occurrence (tab k).base.data

namespace EvenOccurrence

variable {k : Fin 4}

def tile (o : EvenOccurrence k) : PhysicalTile 3 String :=
  renderSelect k false o.sourceTile

def pred (o : EvenOccurrence k) : Direction 3 := σk k o.sourcePred

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence



end

-- source: Tile.Construction.Orientation.OddCore
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OddCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The odd Q6 core sources: framed station occurrences, working-reset roles, periodic-return
roles and retained seal roles. -/
inductive Src where
  | station (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
      (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length)
  | reset (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
  | ret (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role)
  | seal (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role)

/-- The physical tile of a source. -/
noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .station turn s b k hk =>
      Tile.Construction.Prefix.StationContact.frameTile turn
          ((Tile.Construction.Prefix.StationRoute.route s b)[k]'hk).2
  | .reset turn r => Tile.Construction.Prefix.WorkingResetContact.frameRole turn r
  | .ret turn r => Tile.Construction.Prefix.PeriodicReturnContact.frameRole turn r
  | .seal turn r => Tile.Construction.Prefix.SealReceivers.frameRole turn r

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .station turn s b k _ => turnJ turn (Tile.Construction.Prefix.StationRoute.inDir s b k)
  | .reset turn r => turnJ turn (Tile.Construction.Prefix.WorkingResetContact.roleIn r)
  | .ret turn r => turnJ turn (Tile.Construction.Prefix.PeriodicReturnContact.roleIn r)
  | .seal turn r => turnJ turn (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInF r)

/-- The `ConeLaw` clause of one source. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

end Tile.Construction.Orientation.OddCore



end

-- source: Tile.Construction.Orientation.SelectBFReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectBFReceiver

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Label PTile)

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedClassifier (Receiver queryLabel)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

def reference (k : Fin 4) (idx : Index) : System 3 String :=
  Tile.Construction.Travel.TdnJ.oneTileSystem Tile.Construction.Platform.TileNumbering.glue
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock
    (renderKeyed k idx) (Tile.Construction.Orientation.SelectKeyedRoles.member_U5 k idx)

end Tile.Construction.Orientation.SelectBFReceiver



end

-- source: Tile.Construction.Orientation.SelectExtras
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectExtras

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

abbrev Key := Tile.Construction.Family.SelectKeyedRoute.Key

/-- The installed semantic key numbering, not a state-table index. -/
def keyCode : Key → Nat
  | .align => 0 | .pace => 2 | .fup => 1 | .bterm => 3

def sourceHead (key : Key) : PTile :=
  Tile.Construction.Select.Select.mk none none (some (37, [keyCode key])) none none
    (some (keyCode key, []))

def sourceBlank : PTile := Tile.Construction.Select.Select.mk none none none none none none

def tile (k : Fin 4) (key : Key) : PhysicalTile 3 String :=
  renderSelect k false (sourceHead key)

def pred (k : Fin 4) : Direction 3 := σk k ym

def output (k : Fin 4) : Direction 3 := σk k zp

def inputLabel (k : Fin 4) (key : Key) : String :=
  Tile.Construction.Select.Fibres.rlab k (37, [keyCode key])

def outputLabel (k : Fin 4) (key : Key) : String :=
  Tile.Construction.Select.Fibres.rlab k (keyCode key, [])

end Tile.Construction.Orientation.SelectExtras



end

-- source: Tile.Construction.Orientation.SelectKeyedLaunch
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedLaunch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedClassifier (queryLabel)

open Tile.Construction.Orientation.SelectOccurrence (EvenOccurrence)

open Tile.Construction.Labels.SelExhaustion (σk DigitBF bfStem)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Exactly the two BF consumer keys whose odd return launches even SELECT. -/
inductive LaunchKey | align | pace

def sourceKey : LaunchKey → Key
  | .align => .align
  | .pace => .pace

def index (c : LaunchKey) : Index := ⟨true, sourceKey c, .head 50⟩

def tile (k : Fin 4) (c : LaunchKey) : PhysicalTile 3 String := renderKeyed k (index c)

def input (k : Fin 4) : Direction 3 := σk k zm

def output (k : Fin 4) : Direction 3 := σk k zp

def query (k : Fin 4) (c : LaunchKey) : String := queryLabel k true (sourceKey c) .launch

end Tile.Construction.Orientation.SelectKeyedLaunch



end

-- source: Tile.Construction.Orientation.Lft
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Lft

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

abbrev rot := Tile.Construction.Travel.TrvStationOrient.rot

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- All original LIFT1/COPY tiles in every outer frame. -/
abbrev Src := Fin 4 × {t : PhysicalTile 3 String // t ∈
                        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock}

noncomputable def input0 (s : Src) : Direction 3 :=
  Classical.choose (Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented s.2.val
      s.2.property)

def tileRaw (s : Src) : PhysicalTile 3 String := Tile.Construction.Frames.Frozen.tile s.1 s.2.val

noncomputable def input (s : Src) : Direction 3 := rot s.1 (input0 s)

def SameBlock (u : PhysicalTile 3 String) : Prop :=
  ∃ (f : Fin 4) (t : PhysicalTile 3 String),
    t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock ∧
        Tile.Construction.Frames.Frozen.tile f t = u

/-- The actual full first TRAVEL station tile, with its receiving face. -/
def TRVChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (f : Fin 4) (p : Parity) (mu : Bool),
    Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvReader.readerTile p
      (Tile.Construction.Travel.TrvControl.initial (if mu then .T else .D)) false .lu) = u ∧
      e.opposite = zm

def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ TRVChild u e

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag spellG spellG2)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Lift.LftCopyGrammar (copyStationTile copyRouteTile)

inductive Native where
  | liftStation (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
      (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b))
  | liftRoute (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
      (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
          (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE)
  | copyStation (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
      (en : Ent) (hen : en ∈ ents p b b)
  | copyRoute (p : Parity) (j : Pass) (mu : Mode)
      (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
          (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE)

def Native.tile : Native → PhysicalTile 3 String
  | .liftStation p s b en _ => Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en
  | .liftRoute p k en _ => Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en
  | .copyStation p j mu b en _ => copyStationTile p j mu b en
  | .copyRoute p j mu en _ => copyRouteTile p j mu en

def Native.label : Native → String
  | .liftStation p s b en _ => spellG (tag p s b (inLab en))
  | .liftRoute p k en _ => Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k
                              (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)
  | .copyStation p j mu b en _ => spellG2 j mu (tag p identityState b (inLab en))
  | .copyRoute p j mu en _ => Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
                                  (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)

def Native.dir : Native → Direction 3
  | .liftStation _ _ _ en _ => en.ind
  | .liftRoute _ _ en _ => en.ind
  | .copyStation _ _ _ _ en _ => en.ind
  | .copyRoute _ _ _ en _ => en.ind

namespace Boundary

def travelFirst (p : Parity) (mu : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Travel.TrvReader.readerTile p.flip
    (Tile.Construction.Travel.TrvControl.initial (if mu then .T else .D)) false .lu

end Boundary

namespace Dead

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

abbrev State := Tile.Construction.Passes.Lift.Lft1Control.State

def heads : List String :=
  ["c43-r1-reset-start[e,dormant-bad]",
   "c43-r1-reset-start[o,dormant-bad]",
   "c43-r1-reset-start[e,dormant-LFT1.",
   "c43-r1-reset-start[o,dormant-LFT1."]

def query (f : Fin 4) (p : Parity) (q : State) : String :=
  Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q)

def Away (a : String) : Prop :=
  ∃ pre rest, Sep pre heads ∧ a = pre ++ rest

end Dead

def branchEntry (b : Bool) : Tile.Construction.Passes.Lift.Lift1J.Ent :=
  ⟨(2, if b then 2 else 0, 0), Tile.Construction.Passes.Lift.Lift1J.readerTileL b .branch,
    if b then ym else yp⟩

end Tile.Construction.Orientation.Lft



end

-- source: Tile.Construction.Orientation.EvenSplice
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.EvenSplice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The even splice sources: framed Q6ESTITCH roles and framed retained even-seal roles. -/
inductive Src where
  | stitch (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole)
  | eseal (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .stitch turn r => Tile.Construction.Prefix.EvenStitchRoles.frameRole turn r
  | .eseal turn r => Tile.Construction.Prefix.EvenSealContact.frameSeal turn r

/-- The designated input face of a source. -/
def input : Src → Direction 3
  | .stitch turn r => turnJ turn (Tile.Construction.Prefix.EvenStitchContact.roleIn r)
  | .eseal turn r => turnJ turn (Tile.Construction.Prefix.EvenSealContact.sealIn r)

/-- The `ConeLaw` clause of one source, children in this block. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

end Tile.Construction.Orientation.EvenSplice



end

-- source: Tile.Construction.Orientation.DelayIdleTerminal
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.DelayIdleTerminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.PrefixReceivers

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The exact actual-state/phase equation remains part of the generator
domain. Its canonical constructor is `⟨s, ph, hk⟩`. -/
structure IdleState where
  val : DState
  ph : Nat
  hk : keyOf val = .idle ph

theorem idle_live (a : IdleState) : (keyOf a.val).live = true := by
  simp only [a.hk,DKey.live]

def lastIndex (a : IdleState) : Fin (prefixPoints 31 0 (keyOf a.val)).length :=
  ⟨(prefixPoints 31 0 (keyOf a.val)).length - 1, by
    have hp := Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_pos 31 0
        (keyOf a.val) (idle_live a)
    omega⟩

def raw (μ : Mode) (p : Parity) (a : IdleState) : PhysicalTile 3 Label :=
  prefixTile μ p (keyOf a.val) 31 0 (lastIndex a)

def rawPred (a : IdleState) : Direction 3 :=
  prefixIncoming (keyOf a.val) (lastIndex a)

def source (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    PhysicalTile 3 String := dlyRenderedTile j (raw μ p a)

def pred (a : IdleState) (j : Fin 4) : Direction 3 :=
  (Tile.Construction.Family.FrameAction.standard String).rotDir j (rawPred a)

end Tile.Construction.Orientation.DelayIdleTerminal



end

-- source: Tile.Construction.Orientation.SelectOddExtras
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOddExtras

open Tile.ATAM Tile.Geometry

open Tile.Checker.CBPDescriptor (Template)

open Tile.Construction.Select.StoreSpelling (NoB NoByte)

open Tile.Construction.Select.Select (PTile Label xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index spell stem keyName)

open Tile.Construction.Orientation.SelectExtras (keyCode)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

attribute [local irreducible] Tile.Construction.Select.Select.Data.stock
    Tile.Construction.Select.Select.Data.rows

/-- The actual odd heads use reset class 42, with the same semantic key
numbering as the installed even heads. -/
def sourceHead (key : Key) : PTile :=
  Tile.Construction.Select.Select.mk none none (some (42, [keyCode key])) none none
    (some (keyCode key, []))

def sourceBlank : PTile := Tile.Construction.Select.Select.mk none none none none none none

end Tile.Construction.Orientation.SelectOddExtras



end

-- source: Tile.Construction.Orientation.SelectHeadBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeadBoundary

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Orientation.SelectExtras Tile.Construction.Orientation.SelectKeyedFibre

open Tile.Construction.Orientation.SelectKeyedTail

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

def keyClass (key : Key) : Fin 4 :=
  ⟨keyCode key, by cases key <;> simp [keyCode]⟩

end Tile.Construction.Orientation.SelectHeadBoundary



end

-- source: Tile.Construction.Orientation.Prefixe
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Prefixe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.stationPiece
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.seg
      Tile.Construction.Prefix.EvenRoute.segStart

/-- All actual original source occurrences; no contact certificate is stored. -/
structure Src where
  turn : Fin 4
  state : State
  bit : Bool
  index : Fin (route state bit).length

/-- The full original physical tile at the occurrence, in its installed frame. -/
def tileRaw (s : Src) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile s.turn (cell s.state s.bit s.index.val).2

/-- The original chronological input, with the same frame. -/
noncomputable def input (s : Src) : Direction 3 :=
  turnJ s.turn (inDir s.state s.bit s.index.val)

/-- Embed a segment ordinal using the checked original route boundary. -/
def ofSegment (turn : Fin 4) (s : State) (b : Bool) (X : Seg)
    (i : Nat) (hi : i < (seg s b X).length) : Src :=
  ⟨turn, s, b, ⟨segStart s b X + i, segStart_le s b X i hi⟩⟩

section Reader

open Tile.Construction.Prefix.ReaderSchedule (Edge ordinal out targetRole)

open Tile.Construction.Prefix.EvenReaderGeometry Tile.Construction.Prefix.EvenReaderRoute

end Reader

section Return

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (returnFirst)

end Return

/-- The only direct out-of-core receiver alternative in the nine segment laws.
It includes Q6ESTITCH and the retained even seal through their existing source type. -/
def ExternalChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ s : Tile.Construction.Orientation.EvenSplice.Src,
    Tile.Construction.Orientation.EvenSplice.tileRaw s = u ∧
      e.opposite = Tile.Construction.Orientation.EvenSplice.input s

/-- Input, another original even-core source, or the exact existing even-splice block. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
        ExternalChild u e

end Tile.Construction.Orientation.Prefixe



end

-- source: Tile.Construction.Orientation.DelayRetained
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.DelayRetained

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Orientation.DelayIdleTerminal (IdleState)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The retained DELAY sources of this block: idle-prefix terminals, continuing tail forks and
the TRAVEL initial reader of the gate label. -/
inductive Src where
  | idle (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4)
  | tailFork (μ : Mode) (p : Parity) (s : DState)
      (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (j : Fin 4)
  | travelLU (r : Fin 4) (μ : Mode) (p : Parity)

/-- The physical tile of a source. -/
noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .idle μ p a j => Tile.Construction.Orientation.DelayIdleTerminal.source μ p a j
  | .tailFork μ p s _ j =>
      dlyRenderedTile j (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p
          (keyOf s))
  | .travelLU r μ p => Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .idle _ _ a j => Tile.Construction.Orientation.DelayIdleTerminal.pred a j
  | .tailFork _ _ _ _ j => (Tile.Construction.Family.FrameAction.standard String).rotDir j xp
  | .travelLU _ _ _ => zm

end Tile.Construction.Orientation.DelayRetained



end

-- source: Tile.Construction.Orientation.Cone
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Cone

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- A seed port face: `zp` carrying a port label. -/
def PortFace (t : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  d = zp ∧ ∃ l, t zp = some l ∧ Tile.Construction.Seed.RootedNative.portP l

/-- The excluded face of a tile off the cone: a port face, on a tile with another face. -/
def Ex (t : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile) (d : Direction 3) :
    Prop :=
  PortFace t.val d ∧ ∃ d', d' ≠ zp ∧ (t.val d').isSome = true

section Cone

variable {Src : Type} (tile : Src → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (input : Src → Direction 3)

/-- The cone carrier: the tiles of the sources. -/
def InCone (t : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile) : Prop := ∃ s,
    tile s = t

/-- **The cone certificate.** -/
noncomputable def certificate : Certificate := by
  classical
  exact ⟨fun t => if InCone tile t then
      Finset.univ.filter fun d => ∃ s, tile s = t ∧ input s = d
    else Finset.univ.filter fun d => (t.val d).isSome = true ∧ ¬ Ex t d⟩

theorem mem_predecessors (t : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
    (d : Direction 3) :
    d ∈ (certificate tile input).predecessors t ↔
      (∃ s, tile s = t ∧ input s = d) ∨
        (¬ InCone tile t ∧ (t.val d).isSome = true ∧ ¬ Ex t d) := by
  classical
  unfold certificate
  by_cases h : InCone tile t
  · simp only [if_pos h, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Or.inl, fun hd => hd.elim id (fun hd => absurd h hd.1)⟩
  · simp only [if_neg h, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hd => Or.inr ⟨h, hd⟩, fun hd => hd.elim ?_ (fun hd => hd.2)⟩
    rintro ⟨s, hs, -⟩
    exact absurd ⟨s, hs⟩ h

/-- The role of a source. -/
def sourceRole (s : Src) : Role (certificate tile input) :=
  ⟨tile s, ⟨input s, (mem_predecessors tile input _ _).mpr (Or.inl ⟨s, rfl, rfl⟩)⟩⟩

/-- **The cone law, closure built in.** -/
def ConeLaw : Prop :=
  ∀ (s : Src) (u : PhysicalTile 3 String) (e : Direction 3),
    u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tile s).val u e →
      e = input s ∨ ∃ s', (tile s').val = u ∧ e.opposite = input s'

/-- Every U* tile with a port label on `zm` is a cone tile. -/
def ZmClosed : Prop :=
  ∀ u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock, ∀ l, u zm = some l →
    Tile.Construction.Seed.RootedNative.portP l → ∃ s, (tile s).val = u

/-- A seed tile whose `zp` neighbour is vacant has a nonblank face other than `zp`. -/
def GateFaces : Prop :=
  ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (position : Position 3) (t : PhysicalTile 3 String),
    (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed position =
        some t →
    (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
        (nbr position zp) = none →
    ∃ d, d ≠ zp ∧ (t d).isSome = true

end Cone

end Tile.Construction.Orientation.Cone



end

-- source: Tile.Construction.Orientation.Head
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Head

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The HEAD sources: a parity and a frame. -/
abbrev Src := Bool × Fin 4

/-- The physical tile of a source. -/
def tileRaw (s : Src) : PhysicalTile 3 String := ordinaryHead s.1 s.2

/-- The designated input face of a source. -/
def input (_s : Src) : Direction 3 := zm

end Tile.Construction.Orientation.Head



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Structural six-direction ABI, independent of the catalog. -/
theorem direction_surjective (direction : Direction 3) :
    ∃ face : Fin 6, Tile.Construction.Family.Seed.direction face = direction := by
  rcases direction with ⟨axis,sign⟩
  fin_cases axis <;> cases sign
  all_goals first
    | exact ⟨0,rfl⟩
    | exact ⟨1,rfl⟩
    | exact ⟨2,rfl⟩
    | exact ⟨3,rfl⟩
    | exact ⟨4,rfl⟩
    | exact ⟨5,rfl⟩

theorem nonblank_of_face (tile : PhysicalTile 3 String) (direction : Direction 3)
    (label : String) (h : tile direction = some label) : nonblank tile = true := by
  obtain ⟨face,hface⟩ := direction_surjective direction
  apply List.any_eq_true.mpr
  refine ⟨face,by simp,?_⟩
  simpa only [hface,h] using
    (show (some label : Option String).isSome = true from rfl)

theorem mem_nonblankStock_iff (tile : PhysicalTile 3 String) :
    tile ∈ nonblankStock ↔
      tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧ nonblank tile =
          true := by
  unfold nonblankStock
  exact Finset.mem_filter

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end



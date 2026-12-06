-- Prove2me | Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp
-- name    : Tile_Construction_Return_OrderedMerge_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:44:16.824804+00:00
-- url     : https://prove2.me/theorems/941560b3-a542-510f-a971-8109ac4fe44b
-- title:
--   Return.OrderedMerge and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Return.KeyedReturnLinks`, `Tile.Construction.Return.OrderedMerge`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/KeyedReturnLinks.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/OrderedMerge.lean

import Definitions.hex_25.hex_ea.Def_Tile_Construction_Tower_PredSeams_grp
import Definitions.hex_3a.hex_1f.Def_Tile_ATAM_Transitivity_part2

-- source: Tile.Construction.Return.KeyedReturnLinks
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

/-- A list of source moves placed by a native frame. -/
def placed (f : NativeFrame) (l : List StringMove) : List Move :=
  l.map fun m => (f.place m.1, m.2)

/-- A port step: `b` is on face `out` of `a`, and the two facing faces carry one port. -/
def PortStep (a b : PhysicalMove 3 Port) : Prop :=
  ∃ (out : Direction 3) (p : Port), nbr a.1 out = b.1 ∧ a.2 out = some p ∧
    b.2 out.opposite = some p

/-- Consecutive entries are port steps. -/
def PortChain (l : List (PhysicalMove 3 Port)) : Prop :=
  ∀ (i : Nat) (h : i + 1 < l.length), PortStep (l[i]'(by omega)) (l[i + 1]'h)

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- The structural `tailEdge 0` text after the side prefix `c43-r1-BF<side>`. -/
def tailText (odd : Bool) (key : Key) : String :=
  ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem odd (.tailEdge 0) ++ "#" ++
    Tile.Construction.Family.SelectKeyedRoute.keyName key

/-- The structural launch text between the side prefix and the station name. -/
def launchHead (p : Bool) : String :=
  ":" ++ "north[north17[base,lo[" ++ Tile.Construction.Family.SelectKeyedRoute.parityName p ++
      "," ++
    Tile.Construction.Family.SelectKeyedRoute.parityName p ++ ":k"

end Spell

/-- Every shape starts with the LU slot `(-1,1,1)`. -/
theorem slots_head (side : Fin 4) (odd b bp : Bool) :
    ((cbpData side odd).slots b bp).head? =
      some (Tile.Construction.Select.Select.pos (-1) 1 1, (cbpData side odd).luKind,
          Tile.Construction.Select.Select.Mode.plain) := by
  fin_cases side <;> cases odd <;> cases b <;> cases bp <;> decide +kernel

end Tile.Construction.Return.KeyedReturnLinks



end

-- source: Tile.Construction.Return.OrderedMerge
section

set_option autoImplicit false

namespace Tile.Construction.Return.OrderedMerge

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.System Tile.ATAM.System.OmegaCausalProjection

open Tile.Construction.Tower.History

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every old occurrence occurs in `J` with its own placement, in the old order. -/
def OrderedExt {G X : (simulator code hcode hseed).State} (H : SourceHistory code hcode hseed G)
    (J : SourceHistory code hcode hseed X) : Prop :=
  ∃ io : H.NonseedOccurrence → J.NonseedOccurrence,
    (∀ o, J.placement (io o) = H.placement o) ∧
    ∀ a b, H.rank a < H.rank b → J.rank (io a) < J.rank (io b)

/-- An old finite index read inside the appended list. -/
def liftFin {α : Type*} (l : List α) (a : α) (i : Fin l.length) : Fin (l ++ [a]).length :=
  ⟨i.val,by rw [List.length_append,List.length_singleton]; exact Nat.lt_succ_of_lt i.isLt⟩

/-- The index of an old omega event after one event is inserted at time `N`. -/
def shiftAt (N i : ℕ) : ℕ := if i < N then i else i+1

section Dovetail

variable (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
  (R : (simulator code hcode hseed).OmegaSequence (L.limitState (simulator code hcode hseed)))

/-- For every old index the left cursor advances from it at some step. -/
theorem dovetail_left_step (i : ℕ) : ∃ n,
    (OmegaDovetail.cursor (simulator code hcode hseed) L R n).leftIndex = i ∧
    (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).leftIndex = i+1 ∧
    (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).rightIndex =
      (OmegaDovetail.cursor (simulator code hcode hseed) L R n).rightIndex := by
  have hex := OmegaDovetail.leftIndex_cofinal (simulator code hcode hseed) L R (i+1)
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have h0 := Nat.find_spec hex
    rw [h,OmegaDovetail.cursor_zero] at h0
    exact Nat.not_succ_le_zero i h0
  obtain ⟨n,hn⟩ : ∃ n, Nat.find hex = n+1 := Nat.exists_eq_succ_of_ne_zero hpos
  have hn0 : i+1 ≤ (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).leftIndex := by
    rw [← hn]; exact Nat.find_spec hex
  have hmin : ¬ i+1 ≤ (OmegaDovetail.cursor (simulator code hcode hseed) L R n).leftIndex :=
    Nat.find_min hex (by omega)
  refine ⟨n,?_⟩
  rcases OmegaDovetail.cursor_index_cases (simulator code hcode hseed) L R n with h | h
  · rw [h.1] at hn0
    exact ⟨by omega,by rw [h.1]; omega,h.2⟩
  · rw [h.1] at hn0
    exact absurd hn0 hmin

/-- The step at which old event `i` is performed. -/
def leftTime (i : ℕ) : ℕ := choose (dovetail_left_step L R i)

end Dovetail

end

end Tile.Construction.Return.OrderedMerge



end



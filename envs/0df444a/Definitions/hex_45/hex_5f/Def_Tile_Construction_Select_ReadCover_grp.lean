-- Prove2me | Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp
-- name    : Tile_Construction_Select_ReadCover_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:24:20.654197+00:00
-- url     : https://prove2.me/theorems/455fe2a5-7725-5199-bb94-598cebd54937
-- title:
--   Select.ReadCover and 4 more modules
-- statement:
--   Definition layer of 5 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Select.PrefixStations`, `Tile.Construction.Select.Input`, `Tile.Construction.Select.Tail`, `Tile.Construction.Select.StationRegistration`, `Tile.Construction.Select.ReadCover`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/PrefixStations.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Input.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Tail.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/StationRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/ReadCover.lean

/- Verified by the designated CHECK. Source-derived delta from an earlier draft: result
c90cd63230abb3df7e849e5f428a060e980a39b9. Reuses accepted canonical prerequisite; original embedded
copy is archived, not duplicated. -/

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp
import Definitions.hex_d4.hex_9f.Def_Tile_Construction_Select_Cube

-- source: Tile.Construction.Select.PrefixStations
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixStations

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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

/-- An installed option path splits at every input boundary. -/
theorem outputPath_split {D : Tile.Construction.Select.Select.Data} :
    ∀ (i₁ i₂ : List Bool) {s t : Nat} {o : List Bool},
      Tile.Construction.Select.PrefixEffect.OutputPath D s (i₁ ++ i₂) o t →
      ∃ o₁ o₂ u, o = o₁ ++ o₂ ∧ Tile.Construction.Select.PrefixEffect.OutputPath D s i₁ o₁ u ∧
        Tile.Construction.Select.PrefixEffect.OutputPath D u i₂ o₂ t
  | [], i₂, s, t, o, h => ⟨[], o, s, rfl, .nil s, h⟩
  | b :: bs, i₂, s, t, o, h => by
    rw [List.cons_append] at h
    cases h with
    | cons _ _ _ out _ r hr hs hb hk h' =>
      obtain ⟨o₁, o₂, u, rfl, h₁, h₂⟩ := outputPath_split bs i₂ h'
      exact ⟨r.bp :: o₁, o₂, u, rfl, .cons s b bs o₁ u r hr hs hb hk h₁, h₂⟩

theorem prefixColumn_exists (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    ∃ tr : SelectColumn role.side role.odd role.word.bits
        ⟨j, lt_trans hj role.column.isLt⟩,
      role.trace.writtenPrefix[j]? = some tr.row.bp := by
  have hjl : j < role.word.bits.length := lt_trans hj role.column.isLt
  have htake : role.word.bits.take role.column.val =
      role.word.bits.take j ++
        (role.word.bits[j] :: (role.word.bits.drop (j + 1)).take (role.column.val - j - 1)) := by
    have h1 : role.column.val = j + (role.column.val - j) := by omega
    have h2 : role.column.val - j = (role.column.val - j - 1) + 1 := by omega
    conv_lhs => rw [h1, List.take_add, List.drop_eq_getElem_cons hjl, h2, List.take_succ_cons]
  have hP := role.trace.path
  rw [htake] at hP
  obtain ⟨o₁, o₂, u, ho, P₁, P₂⟩ := outputPath_split _ _ hP
  cases P₂ with
  | cons _ _ _ out _ r hr hs hb hk _ =>
    refine ⟨⟨o₁, u, P₁, r, hr, hs, hb⟩, ?_⟩
    have hlen : o₁.length = j := by
      rw [P₁.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjl)]
    rw [ho, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self]
    rfl

/-- The column trace of an earlier column `j`, from `role`'s own option path. -/
def prefixColumn (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    SelectColumn role.side role.odd role.word.bits ⟨j, lt_trans hj role.column.isLt⟩ :=
  Classical.choose (prefixColumn_exists role j hj)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The SELECT site of tile index `j` in the LIVE record `p` on segment `s`. -/
def bindingSite (n p : Nat) (s : Fin 4) (j : Nat) : Nat := 4 * n * (p - 1) + n * s.val + j

end

end Tile.Construction.Select.PrefixStations



end

-- source: Tile.Construction.Select.Input
section

set_option autoImplicit false

namespace Tile.Construction.Select.Input

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- The SELECT stage data `(word, side, odd, frame)` were entered from an actual strictly
earlier registered receiver CD occurrence, through its `receiverSelect` edge. -/
def FromReceiver (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence)
    (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (side : Fin 4) (odd : Bool)
    (frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame) : Prop :=
  ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length),
    history.rank src < history.rank child ∧
    (ancestry.registration src).source = .receiver context (.cd index) ∧
    word = context.selectWord ∧ side = context.selectSide ∧ odd = false ∧
    frame = context.selectFrame hcode hseed

end

end Tile.Construction.Select.Input



end

-- source: Tile.Construction.Select.Tail
section

set_option autoImplicit false

namespace Tile.Construction.Select.Tail

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn WordVersion)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

section Generic

variable {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}

theorem output_eq (exit : CbpExit word side odd start) :
    exit.output = exit.trace.writtenPrefix ++ [exit.trace.row.bp] := rfl

theorem prefix_length (exit : CbpExit word side odd start) :
    exit.trace.writtenPrefix.length = word.bits.length - 1 := by
  rw [exit.trace.path.length, List.length_take]
  have := exit.final
  omega

theorem output_length (exit : CbpExit word side odd start) :
    exit.output.length = word.bits.length := by
  rw [output_eq, List.length_append, prefix_length]
  have := exit.final
  simp only [List.length_singleton]
  omega

theorem take_split (W : List Bool) (c m : Nat) (hc : c < m) (hm : m ≤ W.length) :
    W.take m = W.take c ++ (W[c]'(by omega) :: (W.drop (c + 1)).take (m - c - 1)) := by
  have h1 : m = c + (m - c) := by omega
  have h2 : m - c = (m - c - 1) + 1 := by omega
  conv_lhs => rw [h1, List.take_add, List.drop_eq_getElem_cons (by omega), h2, List.take_succ_cons]

theorem col_exists (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    ∃ tr : CbpColumn side odd start word.bits ⟨c, hc⟩,
      tr.writtenPrefix = exit.output.take c ∧
      tr.row.bp = exit.output[c]'(by rw [output_length]; exact hc) ∧
      (c + 1 < word.bits.length → 4 ≤ (cbpData side odd).keyOf tr.state) := by
  have hfin := exit.final
  by_cases hlast : c + 1 < word.bits.length
  · have hP := exit.trace.path
    rw [take_split word.bits c exit.column.val (by omega) (by omega)] at hP
    obtain ⟨o₁, o₂, u, ho, P₁, P₂⟩ := Tile.Construction.Select.PrefixStations.outputPath_split _ _
        hP
    cases P₂ with
    | cons _ _ _ out _ r hr hs hb hk _ =>
      have hlen : o₁.length = c := by
        rw [P₁.length, List.length_take]; omega
      refine ⟨⟨o₁, u, P₁, r, hr, hs, hb⟩, ?_, ?_, fun _ => hk⟩
      · show o₁ = (exit.trace.writtenPrefix ++ [exit.trace.row.bp]).take c
        rw [ho, List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le
          (by omega)]
      · show r.bp = (exit.trace.writtenPrefix ++ [exit.trace.row.bp])[c]'_
        simp only [ho, List.append_assoc]
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
  · have hcol : (⟨c, hc⟩ : Fin word.bits.length) = exit.column := Fin.ext (by simp only; omega)
    rw [hcol]
    refine ⟨exit.trace, ?_, ?_, fun h => absurd h hlast⟩
    · rw [output_eq, List.take_append_of_le_length (by rw [prefix_length]; omega),
        List.take_of_length_le (by rw [prefix_length]; omega)]
    · simp only [output_eq]
      rw [List.getElem_append_right (by rw [prefix_length]; omega)]
      simp [prefix_length]

/-- **The column trace of column `c` of an exit's word.** -/
def colTrace (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    CbpColumn side odd start word.bits ⟨c, hc⟩ :=
  Classical.choose (col_exists exit c hc)

variable (hW : (cbpData side odd).WF)

include hW

end Generic

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

end Selection

end

end Tile.Construction.Select.Tail



end

-- source: Tile.Construction.Select.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.WordTrace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

section Tower

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tower

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select.Data (occList readGuard exitGuard)

open Tile.Construction.Labels.SelExhaustion (tab srcSys σk)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Head.EvenCbpRegistration (even_data station)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- This is the first choice ordinal, not a property of all plain slots. -/
def cut (b : Bool) : Nat := if b then 5 else 8

/-- The general declared-alternative route, without singleton options. -/
def entries (side : Fin 4) (r : Row) (a : Bool) : List (Entry 3 Label) :=
  let D := (tab side).base.data
  (D.slots r.b r.bp).map (D.slotEntry r (D.altOf r.s r.b a)) ++
    [(D.exitMove false (pos 31 1 0) r,none)]

def placed (r : SelectStationRole) (m : PhysicalMove 3 Label) :
    PhysicalMove 3 String :=
  (r.frame.place (Position.translate
    (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) m.1),
    renderSelect r.side r.odd m.2)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem next_bound (r : SelectStationRole) (even : r.odd = false) (a : Bool) :
    r.slot.val+1 < (entries r.side r.trace.row a).length := by
  have bound := r.slot.isLt
  simp only [even,even_data] at bound
  simp only [entries,List.length_append,List.length_map,List.length_singleton]
  omega

def nextEntry (r : SelectStationRole) (even : r.odd = false) (a : Bool) : Entry 3 Label :=
  (entries r.side r.trace.row a)[r.slot.val+1]'(next_bound r even a)

def roleAt (r : SelectStationRole) (row : Row)
    (hr : row ∈ (cbpData r.side r.odd).rows) (hs : row.s=r.trace.row.s) (hb : row.b=r.trace.row.b)
    (j : Nat) (hj : j<((cbpData r.side r.odd).slots row.b row.bp).length) : SelectStationRole where
  word := r.word
  side := r.side
  odd := r.odd
  column := r.column
  trace := ⟨r.trace.writtenPrefix,r.trace.state,r.trace.path,row,hr,
    hs.trans r.trace.source_eq,hb.trans r.trace.read_eq⟩
  slot := ⟨j,hj⟩
  frame := r.frame
  frame_eq := r.frame_eq

end

end Tile.Construction.Select.StationRegistration



end

-- source: Tile.Construction.Select.ReadCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.Q6IndexedWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Select.Q6IndexedWriters

namespace Tile.Construction.Select.ReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The actual normalization writes one output bit per original bit. -/
theorem workingWord_length (context : ReceiverContext code) :
    context.workingWord.length = context.original.bits.length :=
  Tile.Construction.Select.Cube.q6Run_fst_length .head context.original.bits

theorem selectWord_length_eq_original (context : ReceiverContext code) :
    context.selectWord.bits.length = context.original.bits.length :=
  workingWord_length context

/-- Transport the caller's actual SELECT column, preserving its ordinal. -/
def originalColumn (context : ReceiverContext code)
    (column : Fin context.selectWord.bits.length) : Fin context.original.bits.length :=
  ⟨column.val, by rw [← selectWord_length_eq_original context]; exact column.isLt⟩

/-- Merely names the unchanged strip's literal read entry. -/
abbrev readNeed (word : WordVersion) (frame : NativeFrame)
    (column : Fin word.bits.length) : Need :=
  ⟨.read column.val (word.bits.get column),
    frame.place (Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get column)))⟩

end Tile.Construction.Select.ReadGeometry

namespace Tile.Construction.Select.ReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Select.ReadGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Select.ReadCover



end



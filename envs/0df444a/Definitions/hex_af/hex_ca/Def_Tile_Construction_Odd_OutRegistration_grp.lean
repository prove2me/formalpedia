-- Prove2me | Definitions.hex_af.hex_ca.Def_Tile_Construction_Odd_OutRegistration_grp
-- name    : Tile_Construction_Odd_OutRegistration_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:36:55.525948+00:00
-- url     : https://prove2.me/theorems/afca9640-e54a-502d-88b6-a2b5bf415446
-- title:
--   Odd.OutRegistration and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Odd.CbpRegistration`, `Tile.Construction.Odd.OutRegistration`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Passes_Cbp_StationLinks_odd_wf`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/CbpRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/OutRegistration.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf

-- source: Tile.Construction.Odd.CbpRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Odd.CbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace Elbow

/-- The source elbow interchanges the two axes at its private bonds.
The opposite of a moved face moves to the opposite face. -/
def swapFace (e : Direction 3) : Direction 3 :=
  if e = xm then zp else if e = zp then xm else
  if e = xp then zm else if e = zm then xp else e

/-- These are precisely the two private first-store classes of each of
four original shapes. State values and selectors are not inspected. -/
def movedClass (c : Nat) : Prop :=
  c = 116 ∨ c = 127 ∨ c = 194 ∨ c = 195 ∨
  c = 251 ∨ c = 252 ∨ c = 308 ∨ c = 309

instance movedClassDecidable (c : Nat) : Decidable (movedClass c) := by
  unfold movedClass
  infer_instance

/-- Label-directed face transport, preserving the entire numeric label. -/
def faceFor (l : Label) (e : Direction 3) : Direction 3 :=
  if movedClass l.1 then swapFace e else e

/-- Exact full-tile transport. This is used internally for the original
source tiles; it does not forget their other five faces. -/
def TileTransport (old new : PTile) : Prop :=
  ∀ (e : Direction 3) (l : Label), new e = some l ↔ old (faceFor l e) = some l

/-- Transport determines the entire new tile, even when its old tile has
more than one source-slot representation. -/
theorem TileTransport.unique {old u v : PTile}
    (hu : TileTransport old u) (hv : TileTransport old v) : u = v := by
  funext e
  cases h : u e with
  | none =>
      cases k : v e with
      | none => rfl
      | some l =>
          have h' := (hu e l).2 ((hv e l).1 k)
          rw [h] at h'
          cases h'
  | some l =>
      exact ((hv e l).2 ((hu e l).1 h)).symm

/-- The rewriting recursion leaves its skipped prefix intact and replaces
only the matched three constructors. The suffix is universally quantified. -/
theorem slots_of_skips {n : Nat} {slots : List Slot}
    (hskip : Tile.Construction.Select.Decoder.SkipsStore n slots)
    (a b c : Slot) (rest : List Slot)
    (hmatch : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true)
    (hdrop : slots.drop n = a :: b :: c :: rest) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots slots = slots.take n ++
      (Tile.Construction.Select.OddElbowSource.saSlot a ::
          Tile.Construction.Select.OddElbowSource.elbowSlot a b ::
        Tile.Construction.Select.OddElbowSource.sbSlot b c :: rest) := by
  induction hskip with
  | zero slots =>
      change slots = a :: b :: c :: rest at hdrop
      subst slots
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots,if_pos hmatch]
      rfl
  | step p q u tail n noMatch skips ih =>
      have hdrop' : (q :: u :: tail).drop n = a :: b :: c :: rest := by
        simpa only [List.drop_succ_cons] using hdrop
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots,noMatch]
      simp only [Bool.false_eq_true,if_false,List.take_succ_cons,List.cons_append]
      rw [ih hdrop']

/-- The original first-store boundary gives the exact post-elbow shape
without imposing any property of the remaining source suffix. -/
theorem actual_slots (side : Fin 4) (read write : Bool) :
    ∃ a b c : Slot, ∃ rest : List Slot,
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 8 = a :: b :: c ::
          rest ∧
      Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true ∧
      (Tile.Construction.Family.Select.oddData side).elbow.slots read write =
        ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
          (Tile.Construction.Select.OddElbowSource.saSlot a ::
              Tile.Construction.Select.OddElbowSource.elbowSlot a b ::
            Tile.Construction.Select.OddElbowSource.sbSlot b c :: rest) := by
  obtain ⟨a,b,c,rest,hd,hm,_⟩ :=
    Tile.Construction.Select.OddElbowSemantic.odd_first_store_source side read write
  exact ⟨a,b,c,rest,hd,hm,slots_of_skips
    (Tile.Construction.Select.OddElbowSemantic.odd_source_skips_first_store side read write)
      a b c rest hm hd⟩

/-- The source anchor depends only on the actual read branch. -/
def anchor (read : Bool) : Position 3 := pos 0 (if read then 3 else -1) 0

theorem near_removed (read : Bool) (e : Direction 3) :
    let p := nbr (anchor read + pos (-1) 0 0) e.opposite
    p 0 ≤ 1 ∧ p 1 ≤ 4 ∧ (p 0 = -1 → p 2 ≤ 1) := by
  obtain ⟨axis,sign⟩ := e
  cases read <;> fin_cases axis <;> cases sign
  all_goals norm_num [anchor,nbr,Position.translate,Direction.step,Direction.opposite,
    AxisSign.opposite,AxisSign.coefficient,Pi.single_apply,Fin.ext_iff,pos] <;> decide

/-- The source marker for SA, SA2 and SB is respectively its private
west, east and downward symbolic face. -/
def marker (j : Nat) (k : Tile.Construction.Select.Select.Kind) : Face :=
  if j = 0 then k.fxm else if j = 1 then k.fxp else k.fzm

/-- A source tile without any moved class retains all six faces under
label-directed elbow transport. -/
theorem untouched_tile (D : Data) (k : Tile.Construction.Select.Select.Kind)
    (h : ∀ e c selectors, k.face e = some (c,selectors) → ¬ movedClass c)
    (r : Row) : TileTransport (D.tile k r) (D.tile k r) := by
  have no_moved : ∀ e l, D.tile k r e = some l → ¬ movedClass l.1 := by
    intro e l hf
    obtain ⟨⟨c,selectors⟩,hc,hl⟩ := Option.map_eq_some_iff.mp hf
    have he : c = l.1 := congrArg Prod.fst hl
    exact he ▸ h e c selectors hc
  intro e l
  by_cases moved : movedClass l.1
  · constructor
    · intro hf
      exact False.elim (no_moved e l hf moved)
    · intro hf
      exact False.elim (no_moved (faceFor l e) l hf moved)
  · simp only [faceFor,if_neg moved]

theorem data_table (side : Fin 4) :
    Tile.Construction.Family.Select.oddData side = (Tile.Construction.Align.Chain.oddTable
        side).base.data := by
  fin_cases side <;> rfl

theorem lu_transport (side : Fin 4) (state : Nat) :
    TileTransport ((Tile.Construction.Family.Select.oddData side).luTile state)
      ((Tile.Construction.Family.Select.oddData side).luTile state) := by
  apply untouched_tile
  intro e c selectors hf
  have hk : (Tile.Construction.Family.Select.oddData side).luKind = BF0o.k0 := by
    fin_cases side <;> rfl
  rw [hk] at hf
  obtain ⟨axis,sign⟩ := e
  fin_cases axis <;> cases sign
  all_goals simp [BF0o.k0,Kind.face,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals obtain ⟨rfl,rfl⟩ := hf
  all_goals simp [movedClass]

/-- The spatial surgery is a replacement on the source carrier, not a
permutation of the whole lattice. -/
def cellMap (read : Bool) (p : Position 3) : Position 3 :=
  if p = anchor read + pos (-1) 0 0 then anchor read + pos 0 0 1 else p

theorem head (side : Fin 4) (read write : Bool) :
    ((Tile.Construction.Family.Select.oddData side).elbow.slots read write).head? =
      some (pos (-1) 1 1,(Tile.Construction.Family.Select.oddData side).elbow.luKind,
          Mode.plain) := by
  rw [show (Tile.Construction.Family.Select.oddData side).elbow.luKind =
      (Tile.Construction.Family.Select.oddData side).luKind from rfl]
  obtain ⟨a,b,c,rest,hd,_,hn⟩ := actual_slots side read write
  rw [hn]
  have hh := (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).head read write
  rw [List.head?_append,List.head?_take]
  rw [if_neg (by omega),hh]
  rfl

end Elbow

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

def physicalMove (side : Fin 4) (f : NativeFrame) (offset : Position 3)
    (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (f.place (Position.translate offset m.1),renderSelect side true m.2)

end

end Tile.Construction.Odd.CbpRegistration



end

-- source: Tile.Construction.Odd.OutRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Odd.OutRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select.Data (readGuard exitGuard occList)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion OutColumn OutExit Occurrence SourcePiece EntryRef cbpData cbpStationOrigin SourceSuccessor SourceGraph PieceJoin)

open Tile.Construction.Native.SelectClassifier (renderSelect)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

def physicalMove (side : Fin 4) (f : NativeFrame) (offset : Position 3)
    (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (f.place (Position.translate offset m.1),renderSelect side true m.2)

end

end Tile.Construction.Odd.OutRegistration



end



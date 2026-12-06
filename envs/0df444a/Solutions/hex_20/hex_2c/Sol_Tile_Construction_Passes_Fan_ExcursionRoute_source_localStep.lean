-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.ExcursionRoute.source_localStep
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:05:30.962733+00:00
-- url     : https://prove2.me/submissions/c5589760-070d-436d-9789-a57569bd1155

import Theorems.hex_a0.hex_ab.Thm_Tile_Construction_Passes_Fan_ExcursionReceivers_adjacent_opposite
import Theorems.hex_61.hex_3a.Thm_Tile_Construction_Passes_Fan_ExcursionExit_localStep_all
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Construction.Passes.Fan.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralExcursion

theorem excursionPositions_nodup (w : Output) :
    (excursionPositions w).Nodup := by
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> decide +kernel

end Tile.Construction.Passes.Fan.Positions



end

-- source: Tile.Construction.Passes.Fan.ExcursionRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem next_position (w : Output) (i : Fin (excursionPoints w).length) :
    nbr (atPos w i.val) (toward (excursionPoint w i) (successor w i)) = atPos w (i.val + 1) := by
  decide +revert

theorem atPos_injective (w : Output) (i j : Fin (excursionPoints w).length)
    (he : atPos w i.val = atPos w j.val) : i.val = j.val := by
  have hn := Tile.Construction.Passes.Fan.Positions.excursionPositions_nodup w
  have hi : i.val < (Tile.Construction.Passes.Fan.Positions.excursionPositions w).length := by
    simpa [Tile.Construction.Passes.Fan.Positions.excursionPositions] using i.isLt
  have hj : j.val < (Tile.Construction.Passes.Fan.Positions.excursionPositions w).length := by
    simpa [Tile.Construction.Passes.Fan.Positions.excursionPositions] using j.isLt
  apply (List.Nodup.getElem_inj_iff hn (i := i.val) (hi := hi)
    (j := j.val) (hj := hj)).1
  simpa [Tile.Construction.Passes.Fan.Positions.excursionPositions,atPos,i.isLt,j.isLt] using he

theorem next_not_parent (w : Output) (i : Fin (excursionPoints w).length) :
    atPos w (i.val + 1) ≠ pos 2 (storedY w.1) 0 := by
  decide +revert

theorem interior_not_sentinel (w : Output) (i : Fin (excursionPoints w).length) :
    atPos w i.val ≠ pos 3 (storedY w.1) 0 := by
  decide +revert

theorem next_vacant (w : Output) (i : Fin (excursionPoints w).length) :
    atPos w (i.val + 1) ∉ occupied w i.val := by
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact next_not_parent w i he
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    have hj' : j < i.val := Finset.mem_range.mp hj
    have hjb : j < (excursionPoints w).length := by omega
    by_cases hn : i.val + 1 < (excursionPoints w).length
    · have hidx := atPos_injective w ⟨j,hjb⟩ ⟨i.val + 1,hn⟩ he
      simp only [Fin.val_mk] at hidx
      omega
    · have hs : atPos w (i.val + 1) = pos 3 (storedY w.1) 0 := by simp [atPos,hn]
      rw [hs] at he
      exact interior_not_sentinel w ⟨j,hjb⟩ he

theorem previous_position (w : Output) (i : Fin (excursionPoints w).length) :
    nbr (atPos w i.val) (toward (excursionPoint w i) (predecessor w i)) =
      if i.val = 0 then pos 2 (storedY w.1) 0 else atPos w (i.val - 1) := by
  by_cases hz : i.val = 0
  · rcases i with ⟨n,hn⟩
    simp only [Fin.val_mk] at hz
    subst n
    rcases w with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide +revert
  · simp only [hz,↓reduceIte]
    let j : Fin (excursionPoints w).length := ⟨i.val - 1,by omega⟩
    have hji : j.val + 1 = i.val := by dsimp [j]; omega
    have hbound : j.val + 1 < (excursionPoints w).length := by omega
    have hidx : (⟨j.val + 1,hbound⟩ : Fin (excursionPoints w).length) = i := Fin.ext hji
    have hn := next_position w j
    rw [hji] at hn
    have hd := Tile.Construction.Passes.Fan.ExcursionReceivers.adjacent_opposite w j hbound
    rw [hidx] at hd
    rw [← hd,← hn,nbr_nbr_opposite]

theorem previous_occupied (w : Output) (i : Fin (excursionPoints w).length) :
    nbr (atPos w i.val) (toward (excursionPoint w i) (predecessor w i)) ∈ occupied w i.val := by
  rw [previous_position]
  by_cases hz : i.val = 0
  · simp [hz,occupied]
  · simp only [hz,↓reduceIte]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i.val - 1,by simp only [Finset.mem_range]; omega,rfl⟩

/-- The source coordinates discharge the vacancy and predecessor blockers
for every excursion step, including the return-entry sentinel. -/
theorem source_localStep_proof (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied (output s b) i.val)
      ⟨move p s b i.val,toward (excursionPoint (output s b) i) (successor (output s b) i),
        move p s b (i.val + 1)⟩ := by
  have h := localStep_all S hstock hpos p s b i
    (atPos (output s b) i.val) (occupied (output s b) i.val)
    (by rw [next_position]; exact next_vacant _ i)
    (previous_occupied _ i)
  simpa only [move,nextTile,dif_pos i.isLt,next_position] using h

end Tile.Construction.Passes.Fan.ExcursionRoute



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.ExcursionRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.StructuralMachine in
open Tile.Construction.Passes.Fan.StructuralGuide (toward) in
open Tile.Construction.Passes.Fan.StructuralExcursion in
open Tile.Construction.Passes.Fan.Station in
open Tile.Construction.Passes.Fan.ExcursionExit in
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length),
    LocalStepOK S (canonicalIndex S.tileSet) (occupied (output s b) i.val)
      ⟨move p s b i.val,toward (excursionPoint (output s b) i) (successor (output s b) i),
        move p s b (i.val + 1)⟩ :=
  @Tile.Construction.Passes.Fan.ExcursionRoute.source_localStep_proof
end

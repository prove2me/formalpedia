-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.Lift1RouteJ.nodup_all
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:42:00.172233+00:00
-- url     : https://prove2.me/submissions/8c30d83b-233d-4adc-81c9-dd6f6a076390

import Definitions.hex_47.hex_14.Def_Tile_Construction_Passes_Lift_Lift1RouteJBase
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.Lift1RouteJBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

end Mirror

section Shear

variable (base : LR → String)

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

/-- The face grammar, kernel-checked on the five fixed blocks. -/
theorem facesOK_true : facesOK = true := by decide +kernel

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem nodup_all_proof : (allE.map inLabR).Nodup := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.Lift1RouteJ in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey) in
open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove) in
open Tile.Construction.Passes.Lift.Lft1Route (point prior) in
open Tile.Construction.Passes.Fan.StructuralGuide (toward) in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints) in
open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P) in
open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo) in
open Tile.Construction.Passes.Out.BtermLiftJ (dirs) in
open Tile.Construction.Passes.Lift.Lift1J (tileEqB) in
theorem solution :
    (allE.map inLabR).Nodup :=
  @Tile.Construction.Passes.Lift.Lift1RouteJ.nodup_all_proof
end

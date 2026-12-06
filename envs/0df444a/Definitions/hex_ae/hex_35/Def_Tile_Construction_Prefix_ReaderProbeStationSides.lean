-- Prove2me | Definitions.hex_ae.hex_35.Def_Tile_Construction_Prefix_ReaderProbeStationSides
-- name    : Tile_Construction_Prefix_ReaderProbeStationSides
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:26:29.166929+00:00
-- url     : https://prove2.me/theorems/ae35b3fd-c761-4bd9-b3d6-4a7bbc8beeac
-- title:
--   Tile.Construction.Prefix.ReaderProbeStationSides
-- statement:
--   PROBE6 station geometry without the station route certificate.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderProbeStationSides` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderProbeStationSides.lean

import Definitions.hex_43.hex_22.Def_Tile_Construction_Prefix_SealReceivers_grp
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

/-- The Boolean parity used by the source geometry. -/
def probeParity : Parity → Bool
  | .even => false
  | .odd => true

/-- The numeric selector depends only on parity, read bit and written bit. -/
theorem pgeoOf_shape (p : Parity) (s : PState) (b : Bool) :
    pgeoOf p s b = Tile.Construction.Passes.Lift.ProbeGeometry.shape (probeParity p) b
        (pdelta s b).1 := by
  cases p <;> cases s <;> cases b <;> rfl

/-- Every emitted ordinal list has the length of its selected geometry.
This is reduction of the constructor clauses, with no stock lookup. -/
theorem plen_ok (p : Parity) (s : PState) (b : Bool) :
    (pgeom (pgeoOf p s b)).length = (pidx p s b).length := by
  cases p <;> cases s <;> cases b <;> rfl

/-- The numeric template retains all positions of its selected geometry. -/
theorem ptemplate_fst (p : Parity) (s : PState) (b : Bool) :
    (ptemplate p s b).map Prod.fst = pgeom (pgeoOf p s b) :=
  List.map_fst_zip (Nat.le_of_eq (plen_ok p s b))

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

/-- A primitive interval stays in the station slab and meets each boundary
only in the geometric forms allowed by the pass driver. -/
def ProbeBox (a b : ProbePoint) : Prop :=
  -1 ≤ min a.1 b.1 ∧ max a.1 b.1 ≤ 31 ∧
  (min a.1 b.1 ≤ -1 → max a.2.2 b.2.2 ≤ 2 ∧
    (max a.2.1 b.2.1 < 1 ∨ 1 < min a.2.1 b.2.1 ∨
      max a.2.2 b.2.2 < 0 ∨ 0 < min a.2.2 b.2.2)) ∧
  (31 ≤ max a.1 b.1 → 6 ≤ min a.2.2 b.2.2 ∨
    (a.2.1 = 1 ∧ b.2.1 = 1 ∧ a.2.2 = 0 ∧ b.2.2 = 0))

instance (a b : ProbePoint) : Decidable (ProbeBox a b) := by
  unfold ProbeBox
  infer_instance

/-- Only source interval endpoints are checked for the station region. -/
theorem probe_segment_boxes (p b w : Bool) :
    ∀ ab ∈ probeSegments p b w, ProbeBox (firstStep ab.1 ab.2) ab.2 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem probe_box_cell {a b q : ProbePoint}
    (hb : ProbeBox a b) (hq : InBox a b q) : pcellOK (probePosition q) = true := by
  rcases q with ⟨x,y,z⟩
  rcases hb with ⟨hlo,hhi,hleft,hright⟩
  rcases hq with ⟨hx,hx',hy,hy',hz,hz'⟩
  dsimp only at hx hx' hy hy' hz hz'
  simp only [pcellOK, decide_eq_true_eq]
  change -1 ≤ x ∧ x ≤ 31 ∧
    (x = -1 → z ≤ 2 ∧ pos x y z ≠ pos (-1) 1 0) ∧
    (x = 31 → pos x y z = pos 31 1 0 ∨ 6 ≤ z)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hx0
    obtain ⟨hzh, hav⟩ := hleft (by omega)
    refine ⟨by omega, ?_⟩
    intro heq
    have ey : y = 1 := congrFun heq (1 : Fin 3)
    have ez : z = 0 := congrFun heq (2 : Fin 3)
    rcases hav with hav | hav | hav | hav <;> omega
  · intro hx0
    rcases hright (by omega) with hzh | ⟨hay,hby,haz,hbz⟩
    · exact Or.inr (by omega)
    · left
      have ey : y = 1 := by omega
      have ez : z = 0 := by omega
      rw [hx0,ey,ez]

/-- Every station cell lies in its region, by the primitive source interval box. -/
theorem pcell_ok (p : Parity) (s : PState) (b : Bool)
    (q : Position 3) (hq : q ∈ pgeom (pgeoOf p s b)) : pcellOK q = true := by
  rw [pgeoOf_shape, pgeom_shape_segments] at hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨ab,hab,hr⟩ := List.mem_flatMap.mp hr
  exact probe_box_cell (probe_segment_boxes _ _ _ ab hab)
    (axisSegment_inHalfBox _ _ _ hr)

end Tile.Construction.Prefix.Q6serGen



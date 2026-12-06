-- Prove2me | Definitions.hex_cd.hex_a9.Def_Tile_Geometry_Planar_CycleParity
-- name    : Tile_Geometry_Planar_CycleParity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:13:25.795187+00:00
-- url     : https://prove2.me/theorems/cda99bd9-2f95-4456-8ce5-20b715306203
-- title:
--   Tile.Geometry.Planar.CycleParity
-- statement:
--   Finite closed-walk parity on the planar microgrid.
--
--   Definition layer of module `Tile.Geometry.Planar.CycleParity` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Planar/CycleParity.lean

import Definitions.hex_34.hex_7a.Def_Tile_Geometry_Planar_Lattice
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

namespace Tile

namespace Geometry

namespace Planar

open Finset

/-- The indicator of a decidable proposition in `ZMod 2`. -/
def ind (P : Prop) [Decidable P] : ZMod 2 := if P then 1 else 0

theorem ind_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q := by
  unfold ind; split_ifs <;> simp_all

theorem zmod2_add_ne_self_iff (a m : ZMod 2) : a + m ≠ a ↔ m = 1 := by
  revert a m; decide

/-- A primal unit edge of the microgrid: `horizontal b` joins `b` and `b + (1, 0)`,
`vertical b` joins `b` and `b + (0, 1)`. -/
inductive UnitEdge
  | horizontal (base : Point)
  | vertical (base : Point)
  deriving DecidableEq

namespace UnitEdge

/-- The lower-left endpoint. -/
def base : UnitEdge → Point
  | horizontal b => b
  | vertical b => b

/-- The other endpoint. -/
def tip : UnitEdge → Point
  | horizontal b => (b.1 + 1, b.2)
  | vertical b => (b.1, b.2 + 1)

/-- A step `p → q` runs along the edge, in either direction. -/
def Traverses (e : UnitEdge) (p q : Point) : Prop :=
  (p = e.base ∧ q = e.tip) ∨ (p = e.tip ∧ q = e.base)

instance (e : UnitEdge) (p q : Point) : Decidable (e.Traverses p q) := by
  unfold Traverses; infer_instance

theorem traverses_comm (e : UnitEdge) (p q : Point) : e.Traverses p q ↔ e.Traverses q p := by
  unfold Traverses; tauto

end UnitEdge

/-- A dual cell `(a, b)`: the unit square with centre `(a + 1/2, b + 1/2)`. -/
abbrev Cell := ℤ × ℤ

/-- The dual cell above. -/
def Cell.north (c : Cell) : Cell := (c.1, c.2 + 1)

/-- The dual cell to the right. -/
def Cell.east (c : Cell) : Cell := (c.1 + 1, c.2)

/-- The primal edge separating `c` from `c.north`. -/
def Cell.northEdge (c : Cell) : UnitEdge := .horizontal (c.1, c.2 + 1)

/-- The primal edge separating `c` from `c.east`. -/
def Cell.eastEdge (c : Cell) : UnitEdge := .vertical (c.1 + 1, c.2)

/-- The step `p → q` crosses the downward ray from the centre of the dual cell `c`. -/
def RayCross (c : Cell) (p q : Point) : Prop :=
  p.2 = q.2 ∧ p.2 ≤ c.2 ∧ ((p.1 = c.1 ∧ q.1 = c.1 + 1) ∨ (p.1 = c.1 + 1 ∧ q.1 = c.1))

instance (c : Cell) (p q : Point) : Decidable (RayCross c p q) := by
  unfold RayCross; infer_instance

/-- Per-step form of the vertical local difference. -/
theorem ind_rayCross_north (c : Cell) (p q : Point) :
    ind (RayCross c.north p q) = ind (RayCross c p q) + ind (c.northEdge.Traverses p q) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  unfold ind
  by_cases h1 : RayCross (Cell.north (a, b)) (x, y) (x', y') <;>
  by_cases h2 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h3 : (Cell.northEdge (a, b)).Traverses (x, y) (x', y') <;>
  simp only [h1, h2, h3, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross, Cell.north, Cell.northEdge, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip, Prod.mk.injEq] at h1 h2 h3
       omega)

/-- Membership in the half-column `{(c.1 + 1, y) | y ≤ c.2}` below the east neighbour. -/
def StripIn (c : Cell) (r : Point) : Prop := r.1 = c.1 + 1 ∧ r.2 ≤ c.2

instance (c : Cell) (r : Point) : Decidable (StripIn c r) := by
  unfold StripIn; infer_instance

/-- Per-step form of the horizontal local difference: the extra term is the cut indicator
of the half-column `{(c.1 + 1, y) | y ≤ c.2}`. -/
theorem ind_rayCross_east (c : Cell) {p q : Point} (h : UnitStep p q) :
    ind (RayCross c.east p q) = ind (RayCross c p q) + ind (c.eastEdge.Traverses p q) +
      (ind (StripIn c p) + ind (StripIn c q)) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at h
  unfold ind
  by_cases h1 : RayCross (Cell.east (a, b)) (x, y) (x', y') <;>
  by_cases h2 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h3 : (Cell.eastEdge (a, b)).Traverses (x, y) (x', y') <;>
  by_cases h4 : StripIn (a, b) (x, y) <;>
  by_cases h5 : StripIn (a, b) (x', y') <;>
  simp only [h1, h2, h3, h4, h5, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross, Cell.east, Cell.eastEdge, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip, StripIn, Prod.mk.injEq] at h1 h2 h3 h4 h5
       omega)

/-- An axis-parallel closed box `[xmin, xmax] × [ymin, ymax]`. -/
structure Box where
  xmin : ℤ
  xmax : ℤ
  ymin : ℤ
  ymax : ℤ

/-- The box contains a lattice point. -/
def Box.Contains (b : Box) (p : Point) : Prop :=
  b.xmin ≤ p.1 ∧ p.1 ≤ b.xmax ∧ b.ymin ≤ p.2 ∧ p.2 ≤ b.ymax

instance (b : Box) (p : Point) : Decidable (b.Contains p) := by
  unfold Box.Contains; infer_instance

/-- A finite closed nearest-neighbour walk `vertex 0, …, vertex length = vertex 0`.
Values of `vertex` beyond `length` are irrelevant. -/
structure ClosedWalk where
  length : ℕ
  vertex : ℕ → Point
  step : ∀ i < length, UnitStep (vertex i) (vertex (i + 1))
  closed : vertex length = vertex 0

namespace ClosedWalk

variable (w : ClosedWalk)

/-- Sum over the steps of the walk of a per-step value. -/
def stepSum (F : Point → Point → ZMod 2) : ZMod 2 :=
  ∑ i ∈ range w.length, F (w.vertex i) (w.vertex (i + 1))

/-- Traversal multiplicity of an edge: the number of steps along it, either direction. -/
def multiplicity (e : UnitEdge) : ℕ :=
  #{i ∈ range w.length | e.Traverses (w.vertex i) (w.vertex (i + 1))}

/-- Plain membership of an edge in the walk (traversed at least once). -/
def OnWalk (e : UnitEdge) : Prop := ∃ i < w.length, e.Traverses (w.vertex i) (w.vertex (i + 1))

/-- Crossings, with multiplicity, of the downward ray from the centre of `c`. -/
def crossingCount (c : Cell) : ℕ :=
  #{i ∈ range w.length | RayCross c (w.vertex i) (w.vertex (i + 1))}

/-- The GEO1 dual-cell parity `π(c)`. -/
def parity (c : Cell) : ZMod 2 := (w.crossingCount c : ZMod 2)

/-- A simple cycle: at least three steps and no repeated vertex before closing. -/
def IsSimple : Prop :=
  3 ≤ w.length ∧ ∀ i < w.length, ∀ j < w.length, w.vertex i = w.vertex j → i = j

theorem cast_card_eq_stepSum (P : Point → Point → Prop) [∀ p q, Decidable (P p q)] :
    ((#{i ∈ range w.length | P (w.vertex i) (w.vertex (i + 1))} : ℕ) : ZMod 2) =
      w.stepSum (fun p q => ind (P p q)) := by
  rw [natCast_card_filter]; rfl

theorem parity_eq_stepSum (c : Cell) :
    w.parity c = w.stepSum (fun p q => ind (RayCross c p q)) :=
  w.cast_card_eq_stepSum (fun p q => RayCross c p q)

theorem cast_multiplicity_eq_stepSum (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = w.stepSum (fun p q => ind (e.Traverses p q)) :=
  w.cast_card_eq_stepSum (fun p q => e.Traverses p q)

theorem stepSum_congr {F G : Point → Point → ZMod 2}
    (h : ∀ i < w.length, F (w.vertex i) (w.vertex (i + 1)) = G (w.vertex i) (w.vertex (i + 1))) :
    w.stepSum F = w.stepSum G :=
  Finset.sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem stepSum_add (F G : Point → Point → ZMod 2) :
    w.stepSum (fun p q => F p q + G p q) = w.stepSum F + w.stepSum G :=
  Finset.sum_add_distrib

/-- Telescoping: the endpoint indicators of a closed walk sum to zero modulo two. -/
theorem stepSum_ind_add_ind (A : Point → Prop) [DecidablePred A] :
    w.stepSum (fun p q => ind (A p) + ind (A q)) = 0 := by
  have h : ∀ i, ind (A (w.vertex i)) + ind (A (w.vertex (i + 1))) =
      ind (A (w.vertex (i + 1))) - ind (A (w.vertex i)) := by
    intro i; unfold ind; split_ifs <;> decide
  calc w.stepSum (fun p q => ind (A p) + ind (A q))
      = ∑ i ∈ range w.length, ((fun k => ind (A (w.vertex k))) (i + 1) -
          (fun k => ind (A (w.vertex k))) i) := Finset.sum_congr rfl fun i _ => h i
    _ = ind (A (w.vertex w.length)) - ind (A (w.vertex 0)) := Finset.sum_range_sub _ _
    _ = 0 := by rw [w.closed, sub_self]

/-- **GEO1, local difference (vertical neighbours).** -/
theorem parity_north (c : Cell) :
    w.parity c.north = w.parity c + w.multiplicity c.northEdge := by
  rw [w.parity_eq_stepSum c.north, w.parity_eq_stepSum c, w.cast_multiplicity_eq_stepSum,
    ← stepSum_add]
  exact w.stepSum_congr fun i _ => ind_rayCross_north c _ _

/-- **GEO1, local difference (horizontal neighbours).** Uses the even cut of the
half-column `{(c.1 + 1, y) | y ≤ c.2}`. -/
theorem parity_east (c : Cell) :
    w.parity c.east = w.parity c + w.multiplicity c.eastEdge := by
  rw [w.parity_eq_stepSum c.east, w.parity_eq_stepSum c, w.cast_multiplicity_eq_stepSum]
  have hz := w.stepSum_ind_add_ind (StripIn c)
  calc w.stepSum (fun p q => ind (RayCross c.east p q))
      = w.stepSum (fun p q => ind (RayCross c p q) + ind (c.eastEdge.Traverses p q) +
          (ind (StripIn c p) + ind (StripIn c q))) :=
        w.stepSum_congr fun i hi => ind_rayCross_east c (w.step i hi)
    _ = w.stepSum (fun p q => ind (RayCross c p q)) +
          w.stepSum (fun p q => ind (c.eastEdge.Traverses p q)) + 0 := by
        rw [stepSum_add, stepSum_add, ← hz]
    _ = _ := add_zero _

theorem onWalk_iff_pos (e : UnitEdge) : w.OnWalk e ↔ 0 < w.multiplicity e := by
  unfold OnWalk multiplicity
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi, ht⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨mem_range.mpr hi, ht⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨hi, ht⟩ := Finset.mem_filter.mp hi
    exact ⟨i, mem_range.mp hi, ht⟩

/-- On a simple cycle every edge is traversed at most once. -/
theorem multiplicity_le_one (hs : w.IsSimple) (e : UnitEdge) : w.multiplicity e ≤ 1 := by
  unfold multiplicity
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  obtain ⟨hn, hinj⟩ := hs
  have succ_idx : ∀ k < w.length, ∃ k' < w.length, w.vertex (k + 1) = w.vertex k' ∧
      (k' = k + 1 ∨ (k + 1 = w.length ∧ k' = 0)) := by
    intro k hk
    by_cases hk1 : k + 1 < w.length
    · exact ⟨k + 1, hk1, rfl, Or.inl rfl⟩
    · refine ⟨0, by omega, ?_, Or.inr ⟨by omega, rfl⟩⟩
      rw [show k + 1 = w.length by omega, w.closed]
  obtain ⟨i', hi'n, hvi', hi'⟩ := succ_idx i hi.1
  obtain ⟨j', hj'n, hvj', hj'⟩ := succ_idx j hj.1
  rcases hi.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hj.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact hinj i hi.1 j hj.1 (a1.trans b1.symm)
  · have e1 := hinj i hi.1 j' hj'n (a1.trans (b2.symm.trans hvj'))
    have e2 := hinj i' hi'n j hj.1 (hvi'.symm.trans (a2.trans b1.symm))
    omega
  · have e1 := hinj i hi.1 j' hj'n (a1.trans (b2.symm.trans hvj'))
    have e2 := hinj i' hi'n j hj.1 (hvi'.symm.trans (a2.trans b1.symm))
    omega
  · exact hinj i hi.1 j hj.1 (a1.trans b1.symm)

/-- On a simple cycle, odd multiplicity is ordinary edge membership. -/
theorem cast_multiplicity_eq_one_iff (hs : w.IsSimple) (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = 1 ↔ w.OnWalk e := by
  rw [w.onWalk_iff_pos]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (w.multiplicity_le_one hs e) with h | h <;>
    rw [h] <;> decide

/-- **GEO1, simple-cycle corollary (vertical neighbours).** -/
theorem simpleCycle_parity_north_ne_iff (hs : w.IsSimple) (c : Cell) :
    w.parity c.north ≠ w.parity c ↔ w.OnWalk c.northEdge := by
  rw [w.parity_north, zmod2_add_ne_self_iff, w.cast_multiplicity_eq_one_iff hs]

/-- **GEO1, simple-cycle corollary (horizontal neighbours).** -/
theorem simpleCycle_parity_east_ne_iff (hs : w.IsSimple) (c : Cell) :
    w.parity c.east ≠ w.parity c ↔ w.OnWalk c.eastEdge := by
  rw [w.parity_east, zmod2_add_ne_self_iff, w.cast_multiplicity_eq_one_iff hs]

end ClosedWalk

/-- The dual cell on the left of the unit step `p → q` (sharing the step's edge). -/
def leftCell (p q : Point) : Cell :=
  if q.1 = p.1 + 1 ∧ q.2 = p.2 then (p.1, p.2)
  else if q.1 = p.1 - 1 ∧ q.2 = p.2 then (p.1 - 1, p.2 - 1)
  else if q.1 = p.1 ∧ q.2 = p.2 + 1 then (p.1 - 1, p.2)
  else (p.1, p.2 - 1)

/-- The dual cell on the right of the unit step `p → q` (sharing the step's edge). -/
def rightCell (p q : Point) : Cell :=
  if q.1 = p.1 + 1 ∧ q.2 = p.2 then (p.1, p.2 - 1)
  else if q.1 = p.1 - 1 ∧ q.2 = p.2 then (p.1 - 1, p.2)
  else if q.1 = p.1 ∧ q.2 = p.2 + 1 then (p.1, p.2)
  else (p.1 - 1, p.2 - 1)

section CellValues

variable (a b : ℤ)

theorem leftCell_east : leftCell (a, b) (a + 1, b) = (a, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_west : leftCell (a, b) (a - 1, b) = (a - 1, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_north : leftCell (a, b) (a, b + 1) = (a - 1, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_south : leftCell (a, b) (a, b - 1) = (a, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_from_west : leftCell (a - 1, b) (a, b) = (a - 1, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_from_east : leftCell (a + 1, b) (a, b) = (a, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> first | omega | simp

theorem leftCell_from_south : leftCell (a, b - 1) (a, b) = (a - 1, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_from_north : leftCell (a, b + 1) (a, b) = (a, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> first | omega | simp

theorem rightCell_east : rightCell (a, b) (a + 1, b) = (a, b - 1) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem rightCell_west : rightCell (a, b) (a - 1, b) = (a - 1, b) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem rightCell_north : rightCell (a, b) (a, b + 1) = (a, b) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem rightCell_south : rightCell (a, b) (a, b - 1) = (a - 1, b - 1) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

end CellValues

theorem zmod2_eq_add_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a = b + 1 := by
  revert a b; decide

theorem unitStep_to_cases {x q : Point} (h : UnitStep x q) :
    q = (x.1 + 1, x.2) ∨ q = (x.1 - 1, x.2) ∨ q = (x.1, x.2 + 1) ∨ q = (x.1, x.2 - 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := q
  simp only [UnitStep] at h
  simp only [Prod.mk.injEq]
  omega

theorem unitStep_from_cases {u x : Point} (h : UnitStep u x) :
    u = (x.1 - 1, x.2) ∨ u = (x.1 + 1, x.2) ∨ u = (x.1, x.2 - 1) ∨ u = (x.1, x.2 + 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := u
  simp only [UnitStep] at h
  simp only [Prod.mk.injEq]
  omega

namespace ClosedWalk

variable (w : ClosedWalk)

/-- **GEO2, local turn consistency.** At a vertex `x` entered from `u` and left towards
`y ≠ u` (straight, left or right turn), if every walk edge at `x` is one of the two used
edges, the left cells of the two steps have equal parity. -/
theorem leftCell_parity_eq_of_turn {u x y : Point} (hux : UnitStep u x) (hxy : UnitStep x y)
    (hyu : y ≠ u)
    (hfree : ∀ e : UnitEdge, (e.base = x ∨ e.tip = x) → w.OnWalk e →
      e.Traverses u x ∨ e.Traverses x y) :
    w.parity (leftCell u x) = w.parity (leftCell x y) := by
  have hu := unitStep_from_cases hux
  have hy := unitStep_to_cases hxy
  obtain ⟨a, b⟩ := x
  simp only at hu hy
  have free : ∀ e : UnitEdge, (e.base = (a, b) ∨ e.tip = (a, b)) → ¬e.Traverses u (a, b) →
      ¬e.Traverses (a, b) y → (w.multiplicity e : ZMod 2) = 0 := by
    intro e he h1 h2
    have hn : ¬w.OnWalk e := fun hon => (hfree e he hon).elim h1 h2
    rw [w.onWalk_iff_pos, not_lt, Nat.le_zero] at hn
    rw [hn, Nat.cast_zero]
  have zN := free (.vertical (a, b)) (Or.inl rfl)
  have zE := free (.horizontal (a, b)) (Or.inl rfl)
  have zW := free (.horizontal (a - 1, b)) (Or.inr (by simp [UnitEdge.tip]))
  have zS := free (.vertical (a, b - 1)) (Or.inr (by simp [UnitEdge.tip]))
  have hN := w.parity_east (a - 1, b)
  have hE := w.parity_north (a, b - 1)
  have hW := w.parity_north (a - 1, b - 1)
  have hS := w.parity_east (a - 1, b - 1)
  simp only [Cell.east, Cell.north, Cell.eastEdge, Cell.northEdge, sub_add_cancel] at hN hE hW hS
  clear free hfree hux hxy
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hyu
    | (simp only [leftCell_from_west, leftCell_from_east, leftCell_from_south,
          leftCell_from_north, leftCell_east, leftCell_west, leftCell_north, leftCell_south] <;>
       (first
         | rw [zN (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hN
         | clear hN) <;>
       (first
         | rw [zE (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hE
         | clear hE) <;>
       (first
         | rw [zW (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hW
         | clear hW) <;>
       (first
         | rw [zS (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hS
         | clear hS) <;>
       (clear zN zE zW zS hyu
        generalize w.parity (a, b) = tNE at *
        generalize w.parity (a - 1, b) = tNW at *
        generalize w.parity (a - 1, b - 1) = tSW at *
        generalize w.parity (a, b - 1) = tSE at *
        subst_vars
        try rfl))

/-- On a simple cycle with `i + 1 < length` the walk does not immediately backtrack. -/
theorem IsSimple.no_backtrack {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i + 1 < w.length) : w.vertex (i + 1 + 1) ≠ w.vertex i := by
  intro h
  by_cases h2 : i + 1 + 1 < w.length
  · have := hs.2 (i + 1 + 1) h2 i (by omega) h
    omega
  · have hn : i + 1 + 1 = w.length := by omega
    rw [hn, w.closed] at h
    have := hs.2 0 (by omega) i (by omega) h
    have := hs.1
    omega

/-- On a simple cycle the only walk edges at `vertex (i + 1)` are those of steps `i` and
`i + 1`. -/
theorem IsSimple.incident {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    (e : UnitEdge) (he : e.base = w.vertex (i + 1) ∨ e.tip = w.vertex (i + 1))
    (hon : w.OnWalk e) :
    e.Traverses (w.vertex i) (w.vertex (i + 1)) ∨
      e.Traverses (w.vertex (i + 1)) (w.vertex (i + 1 + 1)) := by
  obtain ⟨m, hm, ht⟩ := hon
  have hx : w.vertex (i + 1) = w.vertex m ∨ w.vertex (i + 1) = w.vertex (m + 1) := by
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with he | he <;>
      first
      | exact Or.inl (he.symm.trans h1.symm)
      | exact Or.inr (he.symm.trans h2.symm)
  rcases hx with hx | hx
  · have : i + 1 = m := hs.2 (i + 1) hi m hm hx
    subst this
    exact Or.inr ht
  · by_cases hm1 : m + 1 < w.length
    · have h1 : i + 1 = m + 1 := hs.2 (i + 1) hi (m + 1) hm1 hx
      have : m = i := by omega
      subst this
      exact Or.inl ht
    · have hn : m + 1 = w.length := by omega
      rw [hn, w.closed] at hx
      have := hs.2 (i + 1) hi 0 (by omega) hx
      omega

/-- **GEO2, propagation step.** Consecutive steps of a simple cycle have equal left-side
parity. -/
theorem IsSimple.leftCell_parity_succ {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i + 1 < w.length) :
    w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex (i + 1)) (w.vertex (i + 1 + 1))) :=
  w.leftCell_parity_eq_of_turn (w.step i (by omega)) (w.step (i + 1) hi) (hs.no_backtrack hi)
    (fun e he hon => hs.incident hi e he hon)

theorem parity_ne_south {w : ClosedWalk} (hs : w.IsSimple) (a b : ℤ)
    (h : w.OnWalk (.horizontal (a, b))) : w.parity (a, b - 1) ≠ w.parity (a, b) := by
  have h' := (w.simpleCycle_parity_north_ne_iff hs (a, b - 1)).mpr
    (by simp only [Cell.northEdge, sub_add_cancel]; exact h)
  simp only [Cell.north, sub_add_cancel] at h'
  exact Ne.symm h'

theorem parity_ne_west {w : ClosedWalk} (hs : w.IsSimple) (a b : ℤ)
    (h : w.OnWalk (.vertical (a, b))) : w.parity (a - 1, b) ≠ w.parity (a, b) := by
  have h' := (w.simpleCycle_parity_east_ne_iff hs (a - 1, b)).mpr
    (by simp only [Cell.eastEdge, sub_add_cancel]; exact h)
  simp only [Cell.east, sub_add_cancel] at h'
  exact Ne.symm h'

/-- **GEO2, opposite sides.** The right and left cells of every step of a simple cycle
have opposite parity. -/
theorem IsSimple.rightCell_parity {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i < w.length) :
    w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) + 1 := by
  have hstep := w.step i hi
  have htr : ∀ e : UnitEdge, e.Traverses (w.vertex i) (w.vertex (i + 1)) → w.OnWalk e :=
    fun e he => ⟨i, hi, he⟩
  have hq := unitStep_to_cases hstep
  generalize w.vertex (i + 1) = q at *
  generalize w.vertex i = p at *
  obtain ⟨a, b⟩ := p
  simp only at hq
  apply zmod2_eq_add_one_of_ne
  rcases hq with rfl | rfl | rfl | rfl
  · rw [rightCell_east, leftCell_east]
    exact parity_ne_south hs a b (htr _ (Or.inl ⟨rfl, rfl⟩))
  · rw [rightCell_west, leftCell_west]
    exact Ne.symm (parity_ne_south hs (a - 1) b
      (htr _ (Or.inr ⟨by simp [UnitEdge.tip], rfl⟩)))
  · rw [rightCell_north, leftCell_north]
    exact Ne.symm (parity_ne_west hs a b (htr _ (Or.inl ⟨rfl, rfl⟩)))
  · rw [rightCell_south, leftCell_south]
    exact parity_ne_west hs a (b - 1) (htr _ (Or.inr ⟨by simp [UnitEdge.tip], rfl⟩))

/-- **GEO2, constancy.** Left-side parity is the same at every step of a simple cycle. -/
theorem IsSimple.leftCell_parity_const {w : ClosedWalk} (hs : w.IsSimple) :
    ∀ i < w.length, w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex 0) (w.vertex 1)) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ k ih =>
      rw [← hs.leftCell_parity_succ (by omega : k + 1 < w.length)]
      exact ih (by omega)

end ClosedWalk

end Planar

end Geometry

end Tile



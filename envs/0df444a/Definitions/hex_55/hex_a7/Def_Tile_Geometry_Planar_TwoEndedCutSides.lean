-- Prove2me | Definitions.hex_55.hex_a7.Def_Tile_Geometry_Planar_TwoEndedCutSides
-- name    : Tile_Geometry_Planar_TwoEndedCutSides
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:24:25.633191+00:00
-- url     : https://prove2.me/theorems/55a7c1de-adb8-4eda-bcc1-46afb91d39e1
-- title:
--   Tile.Geometry.Planar.TwoEndedCutSides
-- statement:
--   Sides of a two-ended cut: local laws, calibrated shores, far references.
--
--   Definition layer of module `Tile.Geometry.Planar.TwoEndedCutSides` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Planar/TwoEndedCutSides.lean

import Definitions.hex_e4.hex_1a.Def_Tile_Geometry_Planar_TwoEndedCut
import Definitions.hex_d8.hex_8c.Def_Tile_Geometry_Planar_Turn

namespace Tile

namespace Geometry

namespace Planar

/-- The lower flank cell of a unit edge (below a horizontal edge, left of a vertical one). -/
def UnitEdge.flankLo : UnitEdge → Cell
  | .horizontal b => (b.1, b.2 - 1)
  | .vertical b => (b.1 - 1, b.2)

/-- The upper flank cell of a unit edge (above a horizontal edge, right of a vertical one). -/
def UnitEdge.flankHi : UnitEdge → Cell
  | .horizontal b => b
  | .vertical b => b

/-- A cell is incident to the lattice point `p` when `p` is one of its four corners. -/
def CellIncident (p : Point) (c : Cell) : Prop :=
  (c.1 = p.1 ∨ c.1 = p.1 - 1) ∧ (c.2 = p.2 ∨ c.2 = p.2 - 1)

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem ind_eq_one_iff (P : Prop) [Decidable P] : ind P = 1 ↔ P := by
  unfold ind; split_ifs with h <;> simp [h]

theorem add_ne_self_iff (a i : ZMod 2) : a + i ≠ a ↔ i = 1 := by revert a i; decide

theorem ind_false (P : Prop) [Decidable P] (h : ¬P) : ind P = 0 := by unfold ind; rw [if_neg h]

/-- The endpoints of a cut edge are cut points. -/
theorem cutEdge_endpoints {e : UnitEdge} (h : κ.isCutEdge e) :
    κ.OnCut e.base ∧ κ.OnCut e.tip := by
  obtain ⟨k, hk⟩ := h
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨k, h1⟩, ⟨k + 1, h2⟩⟩
  · exact ⟨⟨k + 1, h2⟩, ⟨k, h1⟩⟩

theorem not_isCutEdge_of_endpoint {p : Point} (hp : ¬κ.OnCut p) {e : UnitEdge}
    (he : e.base = p ∨ e.tip = p) : ¬κ.isCutEdge e := by
  intro h
  have := κ.cutEdge_endpoints h
  rcases he with he | he
  · exact hp (he ▸ this.1)
  · exact hp (he ▸ this.2)

/-- **G1.5, edge form.** The two cells flanking `e` have different side parity iff `e` is a
cut edge. -/
theorem flank_parity_ne_iff (e : UnitEdge) :
    κ.sideParity e.flankHi ≠ κ.sideParity e.flankLo ↔ κ.isCutEdge e := by
  cases e with
  | horizontal b =>
    have h := κ.sideParity_north (b.1, b.2 - 1)
    simp only [Cell.north, Cell.northEdge, sub_add_cancel] at h
    simp only [UnitEdge.flankHi, UnitEdge.flankLo]
    rw [h, add_ne_self_iff, ind_eq_one_iff]
  | vertical b =>
    have h := κ.sideParity_east (b.1 - 1, b.2)
    simp only [Cell.east, Cell.eastEdge, sub_add_cancel] at h
    simp only [UnitEdge.flankHi, UnitEdge.flankLo]
    rw [h, add_ne_self_iff, ind_eq_one_iff]

theorem flank_parity_eq_of_not (e : UnitEdge) (h : ¬κ.isCutEdge e) :
    κ.sideParity e.flankHi = κ.sideParity e.flankLo := by
  by_contra hne
  exact h ((κ.flank_parity_ne_iff e).mp hne)

/-- The four cells at an off-cut point all have the point's parity. -/
theorem cells_at_offcut {p : Point} (hp : ¬κ.OnCut p) {c : Cell} (hc : CellIncident p c) :
    κ.sideParity c = κ.pointParity p := by
  obtain ⟨a, b⟩ := p
  have hW := κ.flank_parity_eq_of_not (.vertical (a, b))
    (κ.not_isCutEdge_of_endpoint hp (Or.inl rfl))
  have hS := κ.flank_parity_eq_of_not (.horizontal (a, b))
    (κ.not_isCutEdge_of_endpoint hp (Or.inl rfl))
  have hSW := κ.flank_parity_eq_of_not (.horizontal (a - 1, b))
    (κ.not_isCutEdge_of_endpoint hp (Or.inr (by simp [UnitEdge.tip])))
  simp only [UnitEdge.flankHi, UnitEdge.flankLo] at hW hS hSW
  obtain ⟨h1, h2⟩ := hc
  simp only at h1 h2
  unfold pointParity
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have : c = (a, b) := Prod.ext h1 h2
    rw [this]
  · have : c = (a, b - 1) := Prod.ext h1 h2
    rw [this, ← hS]
  · have : c = (a - 1, b) := Prod.ext h1 h2
    rw [this, ← hW]
  · have : c = (a - 1, b - 1) := Prod.ext h1 h2
    rw [this, ← hSW]
    exact hW.symm

/-- **G1.5.** (i) Across the cells flanking `e` the parity differs iff `e` is a cut edge;
(ii) at every off-cut point all four incident cells have the point's parity; (iii) adjacent
off-cut points have equal point parity. -/
theorem g1_5 :
    (∀ e : UnitEdge, κ.sideParity e.flankHi ≠ κ.sideParity e.flankLo ↔ κ.isCutEdge e) ∧
    (∀ p, ¬κ.OnCut p → ∀ c, CellIncident p c → κ.sideParity c = κ.pointParity p) ∧
    (∀ p q, UnitStep p q → ¬κ.OnCut p → ¬κ.OnCut q → κ.pointParity p = κ.pointParity q) := by
  refine ⟨κ.flank_parity_ne_iff, fun p hp c hc => κ.cells_at_offcut hp hc, ?_⟩
  intro p q hpq hp hq
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  simp only [UnitStep] at hpq
  -- the cell shared by the two points
  have inc : ∀ a b x y : ℤ, CellIncident (a, b) (x, y) ↔ (x = a ∨ x = a - 1) ∧ (y = b ∨ y = b - 1) :=
    fun _ _ _ _ => Iff.rfl
  have key : ∃ c : Cell, CellIncident (a, b) c ∧ CellIncident (a', b') c := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(a, b), by rw [inc]; omega, by rw [inc]; omega⟩
    · exact ⟨(a', b), by rw [inc]; omega, by rw [inc]; omega⟩
    · exact ⟨(a, b), by rw [inc]; omega, by rw [inc]; omega⟩
    · exact ⟨(a, b'), by rw [inc]; omega, by rw [inc]; omega⟩
  obtain ⟨c, hc1, hc2⟩ := key
  rw [← κ.cells_at_offcut hp hc1, ← κ.cells_at_offcut hq hc2]

/-- Dual-cell adjacency across a non-cut edge. -/
def DualAdj (c c' : Cell) : Prop :=
  (c' = c.east ∧ ¬κ.isCutEdge c.eastEdge) ∨ (c = c'.east ∧ ¬κ.isCutEdge c'.eastEdge) ∨
  (c' = c.north ∧ ¬κ.isCutEdge c.northEdge) ∨ (c = c'.north ∧ ¬κ.isCutEdge c'.northEdge)

/-- Finite dual-cell walks across non-cut edges. -/
def DualReach : Cell → Cell → Prop := Relation.ReflTransGen κ.DualAdj

/-- **G1.6 (primal walks).** A finite unit-step walk whose vertices avoid `OnCut κ` has constant
point parity. -/
theorem pointParity_walk (β : ℕ → Point) (n : ℕ) (hstep : ∀ i < n, UnitStep (β i) (β (i + 1)))
    (hoff : ∀ i ≤ n, ¬κ.OnCut (β i)) : ∀ i ≤ n, κ.pointParity (β i) = κ.pointParity (β 0) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [← ih (by omega)]
    exact (κ.g1_5.2.2 _ _ (hstep i (by omega)) (hoff i (by omega)) (hoff (i + 1) hi)).symm

theorem rayRow_below (d : AxisSign) {y b : ℤ} (h : b < y) : RayRow d y b ↔ d = .negative := by
  cases d <;> simp [RayRow] <;> omega

theorem rayRow_above (d : AxisSign) {y b : ℤ} (h : y ≤ b) : RayRow d y b ↔ d = .positive := by
  cases d <;> simp [RayRow] <;> omega

/-- Cells in a row below the whole core: only the south tails contribute. -/
theorem sideParity_below (c : Cell) (hy : ∀ i ≤ κ.m, c.2 < (κ.core.pt i).2) :
    κ.sideParity c =
      ind (κ.d0 = .negative ∧ κ.X0 ≤ c.1) + ind (κ.d1 = .negative ∧ κ.X1 ≤ c.1) := by
  rw [sideParity_eq]
  have hcore : ∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi := Finset.mem_range.mp hi
    have h1 := hy i (by omega)
    have h2 := hy (i + 1) (by omega)
    apply ind_false
    unfold LeftCross
    omega
  have h0 : c.2 < κ.y0 := hy 0 (Nat.zero_le _)
  have hm : c.2 < κ.y1 := hy κ.m le_rfl
  rw [hcore, zero_add]
  rw [ind_congr (and_congr_left' (rayRow_below κ.d0 h0)),
    ind_congr (and_congr_left' (rayRow_below κ.d1 hm))]

/-- Cells in a row above the whole core: only the north tails contribute. -/
theorem sideParity_above (c : Cell) (hy : ∀ i ≤ κ.m, (κ.core.pt i).2 ≤ c.2) :
    κ.sideParity c =
      ind (κ.d0 = .positive ∧ κ.X0 ≤ c.1) + ind (κ.d1 = .positive ∧ κ.X1 ≤ c.1) := by
  rw [sideParity_eq]
  have hcore : ∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi := Finset.mem_range.mp hi
    have h1 := hy i (by omega)
    have h2 := hy (i + 1) (by omega)
    apply ind_false
    unfold LeftCross
    omega
  have h0 : κ.y0 ≤ c.2 := hy 0 (Nat.zero_le _)
  have hm : κ.y1 ≤ c.2 := hy κ.m le_rfl
  rw [hcore, zero_add]
  rw [ind_congr (and_congr_left' (rayRow_above κ.d0 h0)),
    ind_congr (and_congr_left' (rayRow_above κ.d1 hm))]

/-- Cells west of the whole core have parity zero. -/
theorem sideParity_west (c : Cell) (hx : ∀ i ≤ κ.m, c.1 < (κ.core.pt i).1) :
    κ.sideParity c = 0 := by
  rw [sideParity_eq]
  have hcore : ∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi := Finset.mem_range.mp hi
    have h1 := hx i (by omega)
    apply ind_false
    unfold LeftCross
    omega
  have h0 : c.1 < κ.X0 := hx 0 (Nat.zero_le _)
  have hm : c.1 < κ.X1 := hx κ.m le_rfl
  rw [hcore, ind_false _ (fun h => by have := h.2; omega), ind_false _ (fun h => by have := h.2; omega)]
  rfl

theorem leftValue_neg (hd : κ.d0 = .negative) :
    κ.leftValue = ind (κ.d1 = .negative ∧ κ.X1 < κ.X0) := by
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  have h := (κ.step_cells (-(κ.N0 B : ℤ))).1
  have hc0 : κ.d0.coefficient = -1 := (negative_iff _).mp hd
  have n0 := hB.N0_pos
  have h0 := hB.x0
  have e1 := hB.cutPt_start
  have e2 := κ.cutPt_ray0' (κ.N0 B - 1)
  have hsp : tailRow B κ.d0.coefficient = B.ymin - 1 ∧ (κ.N0 B : ℤ) = κ.y0 - B.ymin + 1 := by
    rcases hB.spec0 with ⟨c, t, hN⟩ | ⟨c, t, hN⟩ <;> omega
  rw [show -(κ.N0 B : ℤ) + 1 = -((κ.N0 B - 1 : ℕ) : ℤ) by omega, e1, e2, hsp.1] at h
  have e3 : κ.y0 + κ.d0.coefficient * ((κ.N0 B - 1 : ℕ) : ℤ) = B.ymin := by
    rw [hc0]; omega
  rw [e3] at h
  have hl := leftCell_from_south κ.X0 B.ymin
  rw [hl] at h
  have hb : ∀ i ≤ κ.m, (κ.X0 - 1, B.ymin - 1).2 < (κ.core.pt i).2 := by
    intro i hi; have := hB i hi; simp only [Box.Contains] at this; simp only; omega
  rw [← h, κ.sideParity_below _ hb]
  simp only
  rw [ind_false _ (fun h => by have := h.2; omega), zero_add]
  apply ind_congr
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

theorem leftValue_pos (hd : κ.d0 = .positive) :
    κ.leftValue = 1 + ind (κ.d1 = .positive ∧ κ.X1 ≤ κ.X0) := by
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  have h := (κ.step_cells (-(κ.N0 B : ℤ))).1
  have hc0 : κ.d0.coefficient = 1 := (positive_iff _).mp hd
  have n0 := hB.N0_pos
  have h0 := hB.x0
  have e1 := hB.cutPt_start
  have e2 := κ.cutPt_ray0' (κ.N0 B - 1)
  have hsp : tailRow B κ.d0.coefficient = B.ymax + 1 ∧ (κ.N0 B : ℤ) = B.ymax + 1 - κ.y0 := by
    rcases hB.spec0 with ⟨c, t, hN⟩ | ⟨c, t, hN⟩ <;> omega
  rw [show -(κ.N0 B : ℤ) + 1 = -((κ.N0 B - 1 : ℕ) : ℤ) by omega, e1, e2, hsp.1] at h
  have e3 : κ.y0 + κ.d0.coefficient * ((κ.N0 B - 1 : ℕ) : ℤ) = B.ymax := by
    rw [hc0]; omega
  rw [e3] at h
  have hl := leftCell_south κ.X0 (B.ymax + 1)
  simp only [add_sub_cancel_right] at hl
  rw [hl] at h
  have hb : ∀ i ≤ κ.m, (κ.core.pt i).2 ≤ (κ.X0, B.ymax).2 := by
    intro i hi; have := hB i hi; simp only [Box.Contains] at this; simp only; omega
  rw [← h, κ.sideParity_above _ hb]
  simp only
  rw [ind_congr (show (κ.d0 = .positive ∧ κ.X0 ≤ κ.X0) ↔ True from ⟨fun _ => trivial, fun _ => ⟨hd, le_rfl⟩⟩)]
  unfold ind
  simp

/-- **G1.7.** Far references and the four-case `leftValue` table. -/
theorem g1_7 :
    (∀ c : Cell, (∀ i ≤ κ.m, c.1 < (κ.core.pt i).1) → κ.sideParity c = 0) ∧
    (∀ c : Cell, (∀ i ≤ κ.m, (κ.core.pt i).1 ≤ c.1) → (∀ i ≤ κ.m, c.2 < (κ.core.pt i).2) →
      κ.sideParity c = ind (κ.d0 = .negative) + ind (κ.d1 = .negative)) ∧
    (∀ c : Cell, (∀ i ≤ κ.m, (κ.core.pt i).1 ≤ c.1) → (∀ i ≤ κ.m, (κ.core.pt i).2 ≤ c.2) →
      κ.sideParity c = ind (κ.d0 = .positive) + ind (κ.d1 = .positive)) ∧
    (κ.d0 = .negative ∧ κ.d1 = .positive → κ.leftValue = 0) ∧
    (κ.d0 = .positive ∧ κ.d1 = .negative → κ.leftValue = 1) ∧
    (κ.d0 = .negative ∧ κ.d1 = .negative → κ.leftValue = ind (κ.X1 < κ.X0)) ∧
    (κ.d0 = .positive ∧ κ.d1 = .positive → κ.leftValue = ind (κ.X0 < κ.X1)) ∧
    (κ.d0 = .negative ∧ κ.d1 = .positive →
      (∀ c : Cell, (∀ i ≤ κ.m, c.1 < (κ.core.pt i).1) → κ.LeftCell c) ∧
      (∀ c : Cell, (∀ i ≤ κ.m, (κ.core.pt i).1 ≤ c.1) →
        ((∀ i ≤ κ.m, c.2 < (κ.core.pt i).2) ∨ (∀ i ≤ κ.m, (κ.core.pt i).2 ≤ c.2)) →
        κ.RightCell c)) := by
  have hW := fun c hc => κ.sideParity_west c hc
  have hE1 : ∀ c : Cell, (∀ i ≤ κ.m, (κ.core.pt i).1 ≤ c.1) → (∀ i ≤ κ.m, c.2 < (κ.core.pt i).2) →
      κ.sideParity c = ind (κ.d0 = .negative) + ind (κ.d1 = .negative) := by
    intro c hx hy
    rw [κ.sideParity_below c hy]
    have a0 : κ.X0 ≤ c.1 := hx 0 (Nat.zero_le _)
    have a1 : κ.X1 ≤ c.1 := hx κ.m le_rfl
    rw [ind_congr (and_iff_left a0), ind_congr (and_iff_left a1)]
  have hE2 : ∀ c : Cell, (∀ i ≤ κ.m, (κ.core.pt i).1 ≤ c.1) → (∀ i ≤ κ.m, (κ.core.pt i).2 ≤ c.2) →
      κ.sideParity c = ind (κ.d0 = .positive) + ind (κ.d1 = .positive) := by
    intro c hx hy
    rw [κ.sideParity_above c hy]
    have a0 : κ.X0 ≤ c.1 := hx 0 (Nat.zero_le _)
    have a1 : κ.X1 ≤ c.1 := hx κ.m le_rfl
    rw [ind_congr (and_iff_left a0), ind_congr (and_iff_left a1)]
  have tN : κ.d0 = .negative ∧ κ.d1 = .positive → κ.leftValue = 0 := by
    rintro ⟨h0, h1⟩
    rw [κ.leftValue_neg h0, ind_false _ (fun h => by have := h.1; rw [h1] at this; cases this)]
  refine ⟨hW, hE1, hE2, tN, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h0, h1⟩
    rw [κ.leftValue_pos h0, ind_false _ (fun h => by have := h.1; rw [h1] at this; cases this)]
    rfl
  · rintro ⟨h0, h1⟩
    rw [κ.leftValue_neg h0]
    apply ind_congr
    simp [h1]
  · rintro ⟨h0, h1⟩
    rw [κ.leftValue_pos h0]
    have hne : κ.X0 ≠ κ.X1 := fun hX => κ.same_col_same_dir_false hX
      (by rw [(positive_iff _).mp h0, (positive_iff _).mp h1])
    by_cases hlt : κ.X1 ≤ κ.X0
    · rw [ind_congr (show (κ.d1 = .positive ∧ κ.X1 ≤ κ.X0) ↔ True from
        ⟨fun _ => trivial, fun _ => ⟨h1, hlt⟩⟩), ind_false (κ.X0 < κ.X1) (by omega)]
      unfold ind; simp; decide
    · rw [ind_false (κ.d1 = .positive ∧ κ.X1 ≤ κ.X0) (fun h => hlt h.2)]
      unfold ind; rw [if_pos (by omega)]; simp
  · rintro ⟨h0, h1⟩
    have hz := tN ⟨h0, h1⟩
    refine ⟨fun c hc => ?_, fun c hx hy => ?_⟩
    · unfold LeftCell; rw [hW c hc, hz]
    · unfold RightCell
      rw [hz]
      rcases hy with hy | hy
      · rw [hE1 c hx hy, h0, h1]; decide
      · rw [hE2 c hx hy, h0, h1]; decide

theorem leftCell_incident {p q : Point} (h : UnitStep p q) :
    CellIncident p (leftCell p q) ∧ CellIncident p (rightCell p q) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  simp only [UnitStep] at h
  unfold leftCell rightCell CellIncident
  constructor <;> (split_ifs <;> simp)

/-- **G1.8 (flank calibration).** Every oriented cut step `p → q` has left cell of parity
`leftValue` and right cell of parity `leftValue + 1`; every cut point has incident cells of both
labels.  No G1.7 and no connectivity is used. -/
theorem g1_8 :
    (∀ p q, κ.IsCutStep p q →
      κ.sideParity (leftCell p q) = κ.leftValue ∧
      κ.sideParity (rightCell p q) = κ.leftValue + 1) ∧
    (∀ p, κ.OnCut p → (∃ c, CellIncident p c ∧ κ.LeftCell c) ∧
      (∃ c, CellIncident p c ∧ κ.RightCell c)) := by
  constructor
  · rintro p q ⟨k, rfl, rfl⟩
    exact κ.step_cells k
  · rintro p ⟨k, rfl⟩
    have hs := κ.step_cells k
    have hi := leftCell_incident (κ.cutPt_unitStep k)
    exact ⟨⟨_, hi.1, hs.1⟩, ⟨_, hi.2, hs.2⟩⟩

/-- The far-ray count `F_d(x) = ∑_{j=0,1} ind (d_j = d ∧ X_j ≤ x)` of **G1.18-cal**. -/
def farCount (d : AxisSign) (x : ℤ) : ZMod 2 :=
  ind (κ.d0 = d ∧ κ.X0 ≤ x) + ind (κ.d1 = d ∧ κ.X1 ≤ x)

theorem pointParity_ray (b : Point) (d : AxisSign) (q : ℕ → Point)
    (hq : ∀ n, q n = (b.1, b.2 + d.coefficient * (n : ℤ))) (k : ℕ)
    (hoff : ∀ n, k ≤ n → ¬κ.OnCut (q n)) :
    ∀ n, k ≤ n → κ.pointParity (q n) = κ.farCount d b.1 := by
  intro n hn
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  obtain ⟨N, hNn, hN1, hN2⟩ : ∃ N : ℕ, n ≤ N ∧ (d = .negative → b.2 - N < B.ymin) ∧
      (d = .positive → B.ymax < b.2 + N) :=
    ⟨n + (b.2 - B.ymin).toNat + (B.ymax - b.2).toNat + 1, by omega, fun _ => by omega,
      fun _ => by omega⟩
  have hc := coeff_cases d
  have hstep : ∀ i < N - n, UnitStep (q (n + i)) (q (n + i + 1)) := by
    intro i _
    rw [hq, hq]
    rcases hc with h | h <;> (simp only [UnitStep, h, true_and]; push_cast; omega)
  have hw := κ.pointParity_walk (fun i => q (n + i)) (N - n) hstep
    (fun i hi => hoff (n + i) (by omega)) (N - n) le_rfl
  have e : n + (N - n) = N := by omega
  simp only [e, Nat.add_zero] at hw
  rw [← hw]
  cases d with
  | negative =>
    have h1 := hN1 rfl
    have := κ.sideParity_below (q N) (fun i hi => by
      have := hB i hi; simp only [Box.Contains] at this
      rw [hq]; simp only [AxisSign.coefficient]; omega)
    rw [hq] at this
    unfold pointParity farCount
    rw [hq]
    exact this
  | positive =>
    have h1 := hN2 rfl
    have := κ.sideParity_above (q N) (fun i hi => by
      have := hB i hi; simp only [Box.Contains] at this
      rw [hq]; simp only [AxisSign.coefficient]; omega)
    rw [hq] at this
    unfold pointParity farCount
    rw [hq]
    exact this

/-- **G1.18-cal.** Calibrated vertical rays for all four outward sign pairs: along a ray
`q_n = b + n · v(d)` (`d ∈ {d0,d1}`, start index `k ∈ {0,1}`) avoiding the cut from index `k` on,
the point parity is the constant `F_d(b.x)`, and strict left/right is decided by comparing it with
`leftValue`.  (`k = 0` is the closed start, `k = 1` the open one.) -/
theorem g1_18_cal (b : Point) (d : AxisSign) (_hd : d = κ.d0 ∨ d = κ.d1) (k : ℕ)
    (_hk : k = 0 ∨ k = 1) (q : ℕ → Point)
    (hq : ∀ n, q n = (b.1, b.2 + d.coefficient * (n : ℤ)))
    (hoff : ∀ n, k ≤ n → ¬κ.OnCut (q n)) :
    ∀ n, k ≤ n → κ.pointParity (q n) = κ.farCount d b.1 ∧
      (κ.StrictLeft (q n) ↔ κ.farCount d b.1 = κ.leftValue) ∧
      (κ.StrictRight (q n) ↔ κ.farCount d b.1 = κ.leftValue + 1) := by
  intro n hn
  have h := κ.pointParity_ray b d q hq k hoff n hn
  refine ⟨h, ?_, ?_⟩
  · unfold StrictLeft
    rw [h]
    exact ⟨fun x => x.2, fun x => ⟨hoff n hn, x⟩⟩
  · unfold StrictRight
    rw [h]
    exact ⟨fun x => x.2, fun x => ⟨hoff n hn, x⟩⟩

/-- **G1.18, upward (south → north) specialization.** For `d0 = south`, `d1 = north` and an upward
ray avoiding the cut from index `k` on, the point parity is `ind (X1 ≤ b.x)`; the ray is strictly
left iff `b.x < X1` and strictly right iff `X1 ≤ b.x`. -/
theorem g1_18_up (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive) (b : Point) (k : ℕ)
    (hk : k = 0 ∨ k = 1) (q : ℕ → Point) (hq : ∀ n, q n = (b.1, b.2 + (n : ℤ)))
    (hoff : ∀ n, k ≤ n → ¬κ.OnCut (q n)) :
    ∀ n, k ≤ n → κ.pointParity (q n) = ind (κ.X1 ≤ b.1) ∧
      (κ.StrictLeft (q n) ↔ b.1 < κ.X1) ∧ (κ.StrictRight (q n) ↔ κ.X1 ≤ b.1) := by
  intro n hn
  have hq' : ∀ n, q n = (b.1, b.2 + AxisSign.positive.coefficient * (n : ℤ)) := by
    intro n; rw [hq]; simp [AxisSign.coefficient]
  have h := κ.g1_18_cal b .positive (Or.inr hd1.symm) k hk q hq' hoff n hn
  have hF : κ.farCount .positive b.1 = ind (κ.X1 ≤ b.1) := by
    unfold farCount
    rw [ind_false (κ.d0 = .positive ∧ κ.X0 ≤ b.1) (fun h => by have := h.1; rw [hd0] at this; cases this),
      ind_congr (and_iff_right_of_imp (fun _ => hd1)), zero_add]
  have hlv : κ.leftValue = 0 := (κ.g1_7.2.2.2.1) ⟨hd0, hd1⟩
  rw [hF, hlv] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]
    unfold ind
    split_ifs with hh <;> simp [hh] <;> omega
  · rw [h3]
    unfold ind
    split_ifs with hh <;> simp [hh] <;> omega

end TwoEndedCut

/-- The cell at `p` on the left of the edge leaving `p` in direction `d` (the "sector" of `d`). -/
def sectorCell (p : Point) (d : Direction 2) : Cell := leftCell p (p + stepVector d)

namespace TwoEndedCut

variable (κ : TwoEndedCut)

/-- The left flank cell of the cut step `k → k + 1`. -/
def LF (i : ℤ) : Cell := leftCell (κ.cutPt i) (κ.cutPt (i + 1))

/-- The right flank cell of the cut step `k → k + 1`. -/
def RF (i : ℤ) : Cell := rightCell (κ.cutPt i) (κ.cutPt (i + 1))

end TwoEndedCut

namespace TwoEndedCut

variable (κ : TwoEndedCut)

/-- A cell is *good* when it is dual-connected to a left or a right flank cell of the cut. -/
def Good (c : Cell) : Prop := κ.DualReach c (κ.LF 0) ∨ κ.DualReach c (κ.RF 0)

/-- **G1.11 / G1.16′ (definition).** A unit edge is `κ`-right if it is a cut edge or both its
flanking cells are `κ`-right. -/
def RightEdge (e : UnitEdge) : Prop :=
  κ.isCutEdge e ∨ (κ.RightCell e.flankLo ∧ κ.RightCell e.flankHi)

/-- **G1.11 (definition).** `σ` lies in the closed right side of `κ`: every `σ`-cut edge is a
`κ`-cut edge or has both flanking cells `κ`-right. -/
def CurveInClosedRight (σ : TwoEndedCut) : Prop := ∀ e : UnitEdge, σ.isCutEdge e → κ.RightEdge e

theorem zmod2_not_self_add_one (a : ZMod 2) : a ≠ a + 1 := by revert a; decide

end TwoEndedCut

end Planar

end Geometry

end Tile



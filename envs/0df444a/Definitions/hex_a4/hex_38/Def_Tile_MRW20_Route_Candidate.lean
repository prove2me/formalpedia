-- Prove2me | Definitions.hex_a4.hex_38.Def_Tile_MRW20_Route_Candidate
-- name    : Tile_MRW20_Route_Candidate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:44:07.749985+00:00
-- url     : https://prove2.me/theorems/a438edaa-1482-49cc-abc1-6fc8ee981720
-- title:
--   Tile.MRW20.Route.Candidate
-- statement:
--   The binding route `r` of Lemma 3.1.
--
--   Definition layer of module `Tile.MRW20.Route.Candidate` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Route/Candidate.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
import Definitions.hex_5a.hex_36.Def_Tile_MRW20_Route_Selector

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Graph

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j k : ℕ)

/-- `P_j P_i = pos(P_i) − pos(P_j)`: the translation taking the copy `P_{j+1..k}` back. -/
def backShift : Position 2 := pathPos P i - pathPos P j

/-- **Row 27a — vertices of `G'`** (mrw. 1106, 1112): `pos(P_i)`, `pos(P_n)` for
`i+1 ≤ n ≤ k`, and `pos(P_n) + P_jP_i` for `j+1 ≤ n ≤ k`. -/
def GraphVertex (x : Position 2) : Prop :=
  x = pathPos P i ∨ (∃ n, i + 1 ≤ n ∧ n ≤ k ∧ x = pathPos P n) ∨
    ∃ n, j + 1 ≤ n ∧ n ≤ k ∧ x = Position.translate (backShift P i j) (pathPos P n)

/-- **Row 27a — edges of `G'`** (mrw. 1107–1112), unordered: the entry edge
`{P_i, P_{i+1}}`, the middle edges `{P_n, P_{n+1}}` (`i+1 ≤ n < k`) and the translated edges
`{P_n + P_jP_i, P_{n+1} + P_jP_i}` (`j+1 ≤ n < k`). -/
def GraphEdge (x y : Position 2) : Prop :=
  s(x, y) = s(pathPos P i, pathPos P (i + 1)) ∨
    (∃ n, i + 1 ≤ n ∧ n < k ∧ s(x, y) = s(pathPos P n, pathPos P (n + 1))) ∨
    ∃ n, j + 1 ≤ n ∧ n < k ∧ s(x, y) =
      s(Position.translate (backShift P i j) (pathPos P n),
        Position.translate (backShift P i j) (pathPos P (n + 1)))

variable {P i j k}

theorem adjacent_of_sym2 {x y a b : Position 2} (h : s(x, y) = s(a, b))
    (hab : Adjacent a b) : Adjacent x y := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hab.symm

/-- Edges of `G'` join grid-adjacent positions. -/
theorem GraphEdge.adjacent (hk : k + 1 < P.nodes.length) {x y : Position 2}
    (h : GraphEdge P i j k x y) (hik : i < k) : Adjacent x y := by
  rcases h with h | ⟨n, -, hn, h⟩ | ⟨n, -, hn, h⟩
  · exact adjacent_of_sym2 h (pathPos_adjacent P (by omega))
  · exact adjacent_of_sym2 h (pathPos_adjacent P (by omega))
  · exact adjacent_of_sym2 h ((pathPos_adjacent P (by omega)).translate _)

/-- The vertex set of `G'` as a finset. -/
def graphFinset (P : TypedPath 2 law) (i j k : ℕ) : Finset (Position 2) :=
  insert (pathPos P i) ((Finset.Icc (i + 1) k).image (pathPos P) ∪
    (Finset.Icc (j + 1) k).image fun n => Position.translate (backShift P i j) (pathPos P n))

theorem mem_graphFinset {x : Position 2} (h : GraphVertex P i j k x) : x ∈ graphFinset P i j k := by
  unfold graphFinset
  rcases h with rfl | ⟨n, h1, h2, rfl⟩ | ⟨n, h1, h2, rfl⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩))

end Graph

section Words

/-- All lists of length `≤ n` with entries in `V`. -/
def boundedLists (V : Finset (Position 2)) : ℕ → Finset (List (Position 2))
  | 0 => {[]}
  | n + 1 => insert [] (V.biUnion fun x => (boundedLists V n).image (x :: ·))

theorem mem_boundedLists (V : Finset (Position 2)) :
    ∀ (n : ℕ) (l : List (Position 2)), l.length ≤ n → (∀ x ∈ l, x ∈ V) → l ∈ boundedLists V n
  | 0, l, hl, _ => by
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]
    exact Finset.mem_singleton_self _
  | n + 1, [], _, _ => Finset.mem_insert_self _ _
  | n + 1, x :: l, hl, hV => by
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hV x (List.mem_cons_self ..), ?_⟩)
    exact Finset.mem_image.mpr ⟨l, mem_boundedLists V n l (by simp at hl; omega)
      (fun y hy => hV y (List.mem_cons_of_mem _ hy)), rfl⟩

/-- Duplicate-free words in a finite set form a finite family. -/
theorem finite_nodup_words (V : Finset (Position 2)) :
    {l : List (Position 2) | l.Nodup ∧ ∀ x ∈ l, x ∈ V}.Finite := by
  refine (boundedLists V V.card).finite_toSet.subset ?_
  rintro l ⟨hnd, hV⟩
  refine mem_boundedLists V _ l ?_ hV
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card fun x hx => hV x (List.mem_toFinset.mp hx)

end Words

section Admissible

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- The last position of a word (`0` for the empty word). -/
def lastPos (q : List (Position 2)) : Position 2 := q.getLast?.getD 0

variable (P i k) in
/-- **Row 28 — terminal contact** (mrw. 1133–1135): the final vertex is half a tile east or
west of `l^k(z)` for some `z ≥ 0` (scale four: horizontal distance `2` from the column of
`glueMid P k`, at a height not below it). -/
def Terminal (q : List (Position 2)) : Prop :=
  ((glueMid P k).1 = 4 * lastPos q 0 + 2 ∨ (glueMid P k).1 = 4 * lastPos q 0 - 2) ∧
    (glueMid P k).2 ≤ 4 * lastPos q 1

variable (P k) in
/-- Micro points of the terminal half segment `[q_last, l^k(z)]` (same height as `q_last`,
between its column and the column of `l^k`). -/
def TerminalPt (q : List (Position 2)) (x : Point) : Prop :=
  x.2 = 4 * lastPos q 1 ∧ min (4 * lastPos q 0) (glueMid P k).1 ≤ x.1 ∧
    x.1 ≤ max (4 * lastPos q 0) (glueMid P k).1

variable (P i k) in
/-- **Row 28 — the curve of a route** (mrw. 1136–1137), its micro points: the entry half bond
`[l^i(0), P_{i+1}]`, the vertices and bonds of `q_{1..}`, and the terminal half segment
`[q_last, l^k(z)]`. -/
def RouteCurve (q : List (Position 2)) (x : Point) : Prop :=
  (∃ t, 2 ≤ t ∧ t ≤ 4 ∧ x = segPt (pathPos P i) (pathPos P (i + 1)) t) ∨
    (∃ y ∈ q.tail, x = scale4Position y) ∨
    (∃ e ∈ q.tail.zip q.tail.tail, ∃ t, t ≤ 4 ∧ x = segPt e.1 e.2 t) ∨
    TerminalPt P k q x

variable (P i k) in
/-- **Row 28 — the unit micro steps of the curve of a route**: the steps of the entry half bond,
of every bond of `q_{1..}`, and of the terminal half segment. -/
def RouteStep (q : List (Position 2)) (x y : Point) : Prop :=
  (∃ t, 2 ≤ t ∧ t < 4 ∧ x = segPt (pathPos P i) (pathPos P (i + 1)) t ∧
      y = segPt (pathPos P i) (pathPos P (i + 1)) (t + 1)) ∨
    (∃ e ∈ q.tail.zip q.tail.tail, ∃ t, t < 4 ∧ x = segPt e.1 e.2 t ∧ y = segPt e.1 e.2 (t + 1)) ∨
    (UnitStep x y ∧ TerminalPt P k q x ∧ TerminalPt P k q y)

/-- **Row 28 — the paper's set `S`** (mrw. 1131–1138): binding paths `q` in `G'` starting with
`pos(P_i) pos(P_{i+1})`, ending half a tile from `l^k(z)`, `z ≥ 0`, with their curve in the
workspace `C`.  "The curve lies in the closed set `C`" is read edge-aware: every micro point is
in the closed right shore and every unit micro step is a cut edge or has both flanking cells
right (`TwoEndedCut.RightEdge`, the reading G1.11 consumes). -/
structure Admissible (h : IsShield S P i j k) (q : List (Position 2)) : Prop where
  firstTwo : q.take 2 = [pathPos P i, pathPos P (i + 1)]
  nodup : q.Nodup
  edges : q.IsChain (GraphEdge P i j k)
  vertices : ∀ x ∈ q, GraphVertex P i j k x
  terminal : Terminal P k q
  curve : ∀ x, RouteCurve P i k q x → h.cut.ClosedRight x
  curve_edges : ∀ x y, RouteStep P i k q x y → ∀ e : UnitEdge, e.Traverses x y → h.cut.RightEdge e

/-- The admissible routes. -/
def candidates (h : IsShield S P i j k) : Set (List (Position 2)) := {q | Admissible h q}

theorem two_le_length_of_take {q : List (Position 2)} {a b : Position 2}
    (h : q.take 2 = [a, b]) : 2 ≤ q.length := by
  have := congrArg List.length h
  simp only [List.length_take, List.length_cons, List.length_nil] at this
  omega

theorem eq_cons_cons_of_take {q : List (Position 2)} {a b : Position 2}
    (h : q.take 2 = [a, b]) : ∃ rest, q = a :: b :: rest := by
  match q, h with
  | x :: y :: rest, h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rest, rfl⟩

/-- **Row 28.**  The admissible routes form a `PositionDomain`. -/
theorem candidates_domain (h : IsShield S P i j k) : PositionDomain (candidates h) where
  two_le _ hq := two_le_length_of_take hq.firstTwo
  nodup _ hq := hq.nodup
  chain _ hq := hq.edges.imp fun {_ _} hxy => GraphEdge.adjacent h.lt_len hxy h.lt_ik
  firstTwo _ hq _ hq' := hq.firstTwo.trans hq'.firstTwo.symm

/-- **Row 28.**  There are finitely many admissible routes. -/
theorem candidates_finite (h : IsShield S P i j k) : (candidates h).Finite :=
  (finite_nodup_words (graphFinset P i j k)).subset fun _ hq =>
    ⟨hq.nodup, fun x hx => mem_graphFinset (hq.vertices x hx)⟩

variable (P i k) in
/-- `pos(P_i), pos(P_{i+1}), …, pos(P_k)`. -/
def srcRoute : List (Position 2) := (List.range (k - i + 1)).map fun t => pathPos P (i + t)

theorem srcRoute_length : (srcRoute P i k).length = k - i + 1 := by simp [srcRoute]

theorem srcRoute_getElem {m : ℕ} (hm : m < (srcRoute P i k).length) :
    (srcRoute P i k)[m] = pathPos P (i + m) := by
  simp [srcRoute]

theorem lastPos_srcRoute (hik : i ≤ k) : lastPos (srcRoute P i k) = pathPos P k := by
  unfold lastPos
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [srcRoute_length]; omega),
    Option.getD_some, srcRoute_getElem]
  congr 1; rw [srcRoute_length]; omega

/-- The glue of a north-visible bond is horizontal. -/
theorem _root_.Tile.MRW20.IsShield.glue_k_horizontal (h : IsShield S P i j k) :
    pathPos P (k + 1) 1 = pathPos P k 1 := by
  have hv := h.vis_k.lattice
  rw [positionPath_vertexAt P (by have := h.lt_len; omega), positionPath_vertexAt P h.lt_len] at hv
  exact horizontal_of_visible (pathPos_adjacent P h.lt_len) (bond_mem P h.lt_len) hv

/-- Points of the cut core: micro point `4i + 2 + t` of `E[P]`, `t ≤ 4(k − i)`. -/
theorem _root_.Tile.MRW20.IsShield.cutPt_walk (h : IsShield S P i j k) {t : ℕ}
    (ht1 : 4 * i + 2 ≤ t) (ht2 : t ≤ 4 * k + 2) :
    h.cut.cutPt ((t - (4 * i + 2) : ℕ) : ℤ) = (microWalk (positionPath P)).pt t := by
  have hm : h.cut.m = 4 * (k - i) := glueCore_len (positionPath P) h.lt_ik.le h.len_pos
  have hik := h.lt_ik
  rw [h.cut.cutPt_core (by positivity) (by rw [hm]; omega), Int.toNat_natCast]
  show MicroPath.pt (glueCore (positionPath P) h.lt_ik.le h.len_pos) _ = _
  rw [glueCore_pt _ _ _ (by omega)]
  congr 1; omega

/-- Micro points of the bonds `P_n P_{n+1}`, `i ≤ n ≤ k`, between the two glue midpoints, as
cut points. -/
theorem _root_.Tile.MRW20.IsShield.cutPt_segPt (h : IsShield S P i j k) {n t : ℕ} (hin : i ≤ n)
    (hnk : n ≤ k) (ht : t ≤ 4) (hlo : n = i → 2 ≤ t) (hhi : n = k → t ≤ 2) :
    h.cut.cutPt ((4 * n + t - (4 * i + 2) : ℕ) : ℤ) =
      segPt (pathPos P n) (pathPos P (n + 1)) t := by
  have hlen := h.lt_len
  have hc : n + 1 < (positionPath P).vertices.length := by rw [positionPath_length]; omega
  have e := microWalk_glue (positionPath P) hc ht
  rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at e
  rw [← e]
  refine h.cutPt_walk ?_ ?_
  · rcases Nat.lt_or_ge i n with hlt | hge
    · omega
    · have := hlo (by omega); omega
  · rcases Nat.lt_or_ge n k with hlt | hge
    · omega
    · have := hhi (by omega); omega

theorem _root_.Tile.MRW20.IsShield.onCut_segPt (h : IsShield S P i j k) {n t : ℕ} (hin : i ≤ n)
    (hnk : n ≤ k) (ht : t ≤ 4) (hlo : n = i → 2 ≤ t) (hhi : n = k → t ≤ 2) :
    h.cut.OnCut (segPt (pathPos P n) (pathPos P (n + 1)) t) :=
  ⟨_, h.cutPt_segPt hin hnk ht hlo hhi⟩

/-- Unit steps of the bonds `P_n P_{n+1}` between the two glue midpoints are cut edges. -/
theorem _root_.Tile.MRW20.IsShield.rightEdge_segPt (h : IsShield S P i j k) {n t : ℕ}
    (hin : i ≤ n) (hnk : n ≤ k) (ht : t < 4) (hlo : n = i → 2 ≤ t) (hhi : n = k → t + 1 ≤ 2)
    {e : UnitEdge} (he : e.Traverses (segPt (pathPos P n) (pathPos P (n + 1)) t)
      (segPt (pathPos P n) (pathPos P (n + 1)) (t + 1))) : h.cut.RightEdge e := by
  refine Or.inl ⟨((4 * n + t - (4 * i + 2) : ℕ) : ℤ), ?_⟩
  have h1 := h.cutPt_segPt hin hnk ht.le hlo (fun hn => by have := hhi hn; omega)
  have h2 := h.cutPt_segPt (t := t + 1) hin hnk ht (fun hn => by have := hlo hn; omega) hhi
  have hidx : (((4 * n + (t + 1) - (4 * i + 2) : ℕ) : ℤ)) =
      ((4 * n + t - (4 * i + 2) : ℕ) : ℤ) + 1 := by
    have : 4 * i + 2 ≤ 4 * n + t := by
      rcases Nat.lt_or_ge i n with hlt | hge
      · omega
      · have := hlo (by omega); omega
    omega
  rw [hidx] at h2
  rw [h1, h2]; exact he

/-- The terminal half segment of `P_{i..k}` is the first half of bond `k`. -/
theorem terminalPt_srcRoute (h : IsShield S P i j k) {x : Point}
    (hx : TerminalPt P k (srcRoute P i k) x) :
    ∃ u, u ≤ 2 ∧ x = segPt (pathPos P k) (pathPos P (k + 1)) u := by
  obtain ⟨hy, hx1, hx2⟩ := hx
  have hik := h.lt_ik
  have hlen := h.lt_len
  rw [lastPos_srcRoute hik.le] at hy hx1 hx2
  have hk1 := h.glue_k_horizontal
  simp only [glueMid, scale4Midpoint] at hx1 hx2
  rcases segPt_cases (pathPos_adjacent P hlen) with ⟨h0, -, e⟩ | ⟨h0, -, e⟩ | ⟨-, h1, -⟩ |
    ⟨-, h1, -⟩
  · rw [h0] at hx1 hx2
    rw [min_eq_left (by omega)] at hx1
    rw [max_eq_right (by omega)] at hx2
    refine ⟨(x.1 - 4 * pathPos P k 0).toNat, by omega, ?_⟩
    rw [e]; ext <;> simp <;> omega
  · rw [h0] at hx1 hx2
    rw [min_eq_right (by omega)] at hx1
    rw [max_eq_left (by omega)] at hx2
    refine ⟨(4 * pathPos P k 0 - x.1).toNat, by omega, ?_⟩
    rw [e]; ext <;> simp <;> omega
  · omega
  · omega

/-- **Row 28 (mrw. 1143–1145).**  `P_{i..k}` is an admissible route: its curve is a sub-curve
of the cut `c`. -/
theorem srcRoute_admissible (h : IsShield S P i j k) : Admissible h (srcRoute P i k) := by
  have hik := h.lt_ik
  have hlen := h.lt_len
  have hget := fun m (hm : m < (srcRoute P i k).length) => srcRoute_getElem (P := P) (i := i)
    (k := k) hm
  have hL := srcRoute_length (P := P) (i := i) (k := k)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [hL]; omega
    · intro m h1 h2
      simp only [List.getElem_take]
      rw [hget]
      simp at h2
      interval_cases m <;> simp
  · unfold srcRoute
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    have := pathPos_inj P (by omega) (by omega) hab
    omega
  · rw [List.isChain_iff_getElem]
    intro m hm
    rw [hget, hget]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨i + m, by omega, by rw [hL] at hm; omega, ?_⟩)
      rw [show i + (m + 1) = i + m + 1 by omega]
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [hget]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i + m, by omega, by rw [hL] at hm; omega, rfl⟩)
  · rw [Terminal, lastPos_srcRoute hik.le]
    have hk1 := h.glue_k_horizontal
    simp only [glueMid, scale4Midpoint]
    rcases segPt_cases (pathPos_adjacent P hlen) with ⟨h0, -, -⟩ | ⟨h0, -, -⟩ | ⟨-, h1, -⟩ |
      ⟨-, h1, -⟩
    · exact ⟨Or.inl (by rw [h0]; ring), by rw [hk1]; omega⟩
    · exact ⟨Or.inr (by rw [h0]; ring), by rw [hk1]; omega⟩
    · omega
    · omega
  · intro x hx
    left
    rcases hx with ⟨t, ht2, ht4, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨e, he, t, ht, rfl⟩ | hx
    · exact h.onCut_segPt le_rfl hik.le ht4 (fun _ => ht2) (fun hk => by omega)
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [List.getElem_tail, hget]
      simp only [List.length_tail, hL] at hm
      rw [← segPt_zero (pathPos P (i + (m + 1))) (pathPos P (i + (m + 1) + 1))]
      exact h.onCut_segPt (by omega) (by omega) (by norm_num) (fun _ => by omega) (fun _ => by omega)
    · obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
      simp only [List.getElem_tail, hget]
      simp only [List.length_tail, hL] at hm
      rw [show i + (m + 1 + 1) = i + (m + 1) + 1 by omega]
      exact h.onCut_segPt (by omega) (by omega) ht (fun _ => by omega) (fun _ => by omega)
    · obtain ⟨u, hu, rfl⟩ := terminalPt_srcRoute h hx
      exact h.onCut_segPt hik.le le_rfl (by omega) (fun _ => by omega) (fun _ => hu)
  · intro x y hxy e he
    rcases hxy with ⟨t, ht2, ht4, rfl, rfl⟩ | ⟨b, hb, t, ht, rfl, rfl⟩ | ⟨hst, hx, hy⟩
    · exact h.rightEdge_segPt le_rfl hik.le ht4 (fun _ => ht2) (fun hk => by omega) he
    · obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp hb
      simp only [List.getElem_tail, hget] at he
      simp only [List.length_tail, hL] at hm
      rw [show i + (m + 1 + 1) = i + (m + 1) + 1 by omega] at he
      exact h.rightEdge_segPt (by omega) (by omega) ht (fun _ => by omega) (fun _ => by omega) he
    · obtain ⟨u, hu, rfl⟩ := terminalPt_srcRoute h hx
      obtain ⟨u', hu', rfl⟩ := terminalPt_srcRoute h hy
      have hstep : u' = u + 1 ∨ u = u' + 1 := by
        rcases segPt_cases (pathPos_adjacent P hlen) with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ |
          ⟨-, -, e⟩ <;> rw [e, e] at hst <;> simp only [UnitStep, Prod.mk.injEq] at hst <;> omega
      rcases hstep with rfl | rfl
      · exact h.rightEdge_segPt hik.le le_rfl (by omega) (fun _ => by omega) (fun _ => hu') he
      · exact h.rightEdge_segPt hik.le le_rfl (by omega) (fun _ => by omega) (fun _ => hu)
          ((UnitEdge.traverses_comm _ _ _).mp he)

theorem candidates_nonempty (h : IsShield S P i j k) : (candidates h).Nonempty :=
  ⟨_, srcRoute_admissible h⟩

/-- **Row 28 (repaired selector `≻_H`).**  The admissible routes have a unique
`succH`-greatest member. -/
theorem exists_unique_qStar (h : IsShield S P i j k) :
    ∃! q, IsSuccHGreatest (candidates h) q :=
  exists_unique_succH_greatest (candidates_domain h) (candidates_finite h) (candidates_nonempty h)

/-- **Row 28 — `q*`**: the `succH`-greatest admissible route. -/
noncomputable def qStar (h : IsShield S P i j k) : List (Position 2) :=
  (exists_unique_qStar h).exists.choose

theorem qStar_spec (h : IsShield S P i j k) : IsSuccHGreatest (candidates h) (qStar h) :=
  (exists_unique_qStar h).exists.choose_spec

theorem qStar_admissible (h : IsShield S P i j k) : Admissible h (qStar h) := (qStar_spec h).1

/-- **Row 28 — `r = q*_{1..}`** (mrw. 1153–1154). -/
noncomputable def route (h : IsShield S P i j k) : List (Position 2) := (qStar h).tail

end Admissible

section Deg

variable {law : Model.InteractionLaw (GluePort Label)}

variable (P : TypedPath 2 law) (i j k : ℕ) in
/-- **Row 28a — DEG** (F r02 B2, P1 §4.1): the **actual final edge** `r_{last−1} r_last` of the
word `r` is `{P_k, P_{k+1}}` and this edge is a translated source edge
`{P_n + P_jP_i, P_{n+1} + P_jP_i}`, `j+1 ≤ n < k`.  Presence of the edge elsewhere in `r`
does not trigger. -/
def FinalEdgeDeg (r : List (Position 2)) : Prop :=
  ∃ pre a b, r = pre ++ [a, b] ∧ s(a, b) = s(pathPos P k, pathPos P (k + 1)) ∧
    ∃ n, j + 1 ≤ n ∧ n < k ∧ s(a, b) =
      s(Position.translate (backShift P i j) (pathPos P n),
        Position.translate (backShift P i j) (pathPos P (n + 1)))

variable (P : TypedPath 2 law) (i j k : ℕ) in
/-- **Row 28a — `r̂`**: drop exactly the final vertex under DEG, keep `r` otherwise. -/
noncomputable def normalize (r : List (Position 2)) : List (Position 2) := by
  classical exact if FinalEdgeDeg P i j k r then r.dropLast else r

variable {P : TypedPath 2 law} {i j k : ℕ} {r : List (Position 2)}

theorem normalize_of_not (hd : ¬FinalEdgeDeg P i j k r) : normalize P i j k r = r := by
  unfold normalize; simp [hd]

theorem normalize_of_deg (hd : FinalEdgeDeg P i j k r) : normalize P i j k r = r.dropLast := by
  unfold normalize; simp [hd]

/-- `r̂` is a prefix of `r`. -/
theorem normalize_prefix : normalize P i j k r <+: r := by
  by_cases hd : FinalEdgeDeg P i j k r
  · rw [normalize_of_deg hd]; exact List.dropLast_prefix r
  · rw [normalize_of_not hd]

/-- Under DEG, `r̂ = pre ++ [a]` is a nonempty strict prefix of `r = pre ++ [a, b]`, ending at
`a`, and the removed edge `ab` is `{P_k, P_{k+1}}`. -/
theorem normalize_deg_data (hd : FinalEdgeDeg P i j k r) :
    ∃ pre a b, r = pre ++ [a, b] ∧ normalize P i j k r = pre ++ [a] ∧
      s(a, b) = s(pathPos P k, pathPos P (k + 1)) := by
  obtain ⟨pre, a, b, rfl, hab, hn⟩ := hd
  refine ⟨pre, a, b, rfl, ?_, hab⟩
  rw [normalize_of_deg ⟨pre, a, b, rfl, hab, hn⟩]
  rw [show pre ++ [a, b] = (pre ++ [a]) ++ [b] by simp, List.dropLast_concat]

theorem normalize_ne_nil (hr : r ≠ []) : normalize P i j k r ≠ [] := by
  by_cases hd : FinalEdgeDeg P i j k r
  · obtain ⟨pre, a, b, -, hn, -⟩ := normalize_deg_data hd
    rw [hn]; simp
  · rwa [normalize_of_not hd]

end Deg

section Cut

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 28a — the route `r̂` used by the cuts and Claims 3.10–3.15.** -/
noncomputable def cutRoute (h : IsShield S P i j k) : List (Position 2) :=
  normalize P i j k (route h)

end Cut

end Route

end MRW20

end Tile



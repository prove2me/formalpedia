-- Prove2me | Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
-- name    : Tile_MRW20_Visibility
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:40:00.185657+00:00
-- url     : https://prove2.me/theorems/17b3a262-9105-42aa-abd5-dd23ba22dbdb
-- title:
--   Tile.MRW20.Visibility
-- statement:
--   MRW20 visibility with the repaired obstacle set, and Lemma 2.3.
--
--   Definition layer of module `Tile.MRW20.Visibility` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Visibility.lean

import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_71.hex_24.Def_Tile_ATAM_Paths_Priority
import Definitions.hex_80.hex_10.Def_Tile_Geometry_Planar_Embedding
import Definitions.hex_55.hex_a7.Def_Tile_Geometry_Planar_TwoEndedCutSides

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*}

/-- **Node 2 (producible path, mrw. 358–376, prose form S04).**  `P` avoids the seed, uses
inventory tiles, and `P_0` is bonded (positive core bond) to an occupied seed node.  This is
the project's seed anchoring; at temperature one `anchored_placementRun` produces exactly
`σ ∪ asm(P)` from the seed (`producible_produces`). -/
def ProduciblePath {d : ℕ} [DecidableEq Label] (S : System d Label) (P : TypedPath d S.glue.interactionLaw) :
    Prop :=
  ∃ parent : Node d (GluePort Label), SeedAnchored S parent P

section Accessors

variable {d : ℕ} {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- The node `P_n` (total accessor: the head past the end). -/
def pathNode (P : TypedPath d law) (n : ℕ) : Node d PortState := P.nodes.getD n P.head

/-- The position `pos(P_n)` (total accessor). -/
def pathPos (P : TypedPath d law) (n : ℕ) : Position d := (pathNode P n).1

theorem pathNode_eq_getElem (P : TypedPath d law) {n : ℕ} (hn : n < P.nodes.length) :
    pathNode P n = P.nodes[n] := by
  unfold pathNode
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

theorem pathPos_eq_getElem (P : TypedPath d law) {n : ℕ} (hn : n < P.nodes.length) :
    pathPos P n = (P.nodes[n]).1 := by
  unfold pathPos; rw [pathNode_eq_getElem P hn]

/-- On a prefix the accessors read the original path. -/
theorem pathNode_take (P : TypedPath d law) {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : n < m)
    (hlen : n < P.nodes.length) : pathNode (P.take m hm) n = pathNode P n := by
  rw [pathNode_eq_getElem _ (by simp; omega), pathNode_eq_getElem _ hlen]
  simp

theorem pathPos_take (P : TypedPath d law) {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : n < m)
    (hlen : n < P.nodes.length) : pathPos (P.take m hm) n = pathPos P n := by
  unfold pathPos; rw [pathNode_take P hm hn hlen]

end Accessors

section Planar

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The positions of a typed path as a `LatticePath` (simple, grid-adjacent). -/
def positionPath (P : TypedPath 2 law) : LatticePath 2 where
  vertices := P.nodes.map Prod.fst
  ne_nil := by simpa using P.ne_nil
  chain := (List.isChain_map _).mpr P.adjacent_chain
  nodup := P.nodup

theorem positionPath_length (P : TypedPath 2 law) :
    (positionPath P).vertices.length = P.nodes.length := by
  simp [positionPath]

theorem positionPath_vertexAt (P : TypedPath 2 law) {n : ℕ} (hn : n < P.nodes.length) :
    (positionPath P).vertexAt n = pathPos P n := by
  rw [LatticePath.vertexAt_eq _ (by rw [positionPath_length]; exact hn), pathPos_eq_getElem P hn]
  simp [positionPath]

/-- Consecutive positions are adjacent. -/
theorem pathPos_adjacent (P : TypedPath 2 law) {a : ℕ} (ha : a + 1 < P.nodes.length) :
    Adjacent (pathPos P a) (pathPos P (a + 1)) := by
  rw [← positionPath_vertexAt P (by omega), ← positionPath_vertexAt P ha]
  exact (positionPath P).adjacent_vertexAt (by rw [positionPath_length]; exact ha)

/-- Positions are pairwise distinct. -/
theorem pathPos_inj (P : TypedPath 2 law) {a b : ℕ} (ha : a < P.nodes.length)
    (hb : b < P.nodes.length) (h : pathPos P a = pathPos P b) : a = b := by
  rw [← positionPath_vertexAt P ha, ← positionPath_vertexAt P hb] at h
  exact (positionPath P).vertexAt_inj (by rw [positionPath_length]; exact ha)
    (by rw [positionPath_length]; exact hb) h

/-- The bond `(pos P_a, pos P_{a+1})` is a bond of `positionPath P`. -/
theorem bond_mem (P : TypedPath 2 law) {a : ℕ} (ha : a + 1 < P.nodes.length) :
    (pathPos P a, pathPos P (a + 1)) ∈ (positionPath P).bonds := by
  rw [← positionPath_vertexAt P (by omega), ← positionPath_vertexAt P ha]
  exact (positionPath P).bond_vertexAt (by rw [positionPath_length]; exact ha)

/-- The scale-four midpoint of `glue(P_a P_{a+1})` (mrw. 605: `((x_a + x_{a+1})/2, y_a)`). -/
def glueMid (P : TypedPath 2 law) (a : ℕ) : Point :=
  scale4Midpoint (pathPos P a) (pathPos P (a + 1))

/-- `glue(P_a P_{a+1})` points in direction `e`: `P_{a+1} = P_a + e` (mrw. 597). -/
def GluePoints (P : TypedPath 2 law) (a : ℕ) (e : Direction 2) : Prop :=
  a + 1 < P.nodes.length ∧ pathPos P (a + 1) = Position.translate e.step (pathPos P a)

theorem gluePoints_east_iff (P : TypedPath 2 law) (a : ℕ) :
    GluePoints P a east ↔ a + 1 < P.nodes.length ∧
      pathPos P (a + 1) 0 = pathPos P a 0 + 1 ∧ pathPos P (a + 1) 1 = pathPos P a 1 := by
  unfold GluePoints
  refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨h0, h1⟩ => ?_⟩
  · rw [h]; simp [east, Direction.step, AxisSign.coefficient]; ring
  · apply position2_ext
    · rw [h0]; simp [east, Direction.step, AxisSign.coefficient]; ring
    · rw [h1]; simp [east, Direction.step, AxisSign.coefficient]

end Planar

section Obstacles

variable [DecidableEq Label] (S : System 2 Label)

/-- **Row 12 (fn. 8, mrw. 616–618).** Unit segments between two adjacent seed tiles, whether
or not they bind. -/
def seedObstacles : Set Segment :=
  {s | Adjacent s.1 s.2 ∧ s.1 ∈ S.seed.support ∧ s.2 ∈ S.seed.support}

/-- **Row 12 (S02/X1 repair).** Unit segments between `P_0` and each adjacent seed tile. -/
def anchorObstacles (P : TypedPath 2 S.glue.interactionLaw) : Set Segment :=
  {s | s.1 = P.head.1 ∧ Adjacent s.1 s.2 ∧ s.2 ∈ S.seed.support}

/-- **Row 12, repaired obstacle set `O(P,σ)`** (S02 REPRODUCED-BY-3, X1 closed): `E[P]`, all
seed–seed unit segments (binding or not), and the unit segments between `P_0` and each
adjacent seed tile. -/
def obstacles (P : TypedPath 2 S.glue.interactionLaw) : Set Segment :=
  pathObstacles (positionPath P) ∪ seedObstacles S ∪ anchorObstacles S P

/-- **Row 12 (visibility, mrw. 597–621, repaired; S03 open ray).**  `glue(P_a P_{a+1})` is
visible from direction `e` (`e = south`: "visible from the south") when the open ray from its
midpoint in direction `e` meets no segment of `O(P,σ)`. -/
def GlueVisible (P : TypedPath 2 S.glue.interactionLaw) (a : ℕ) (e : Direction 2) : Prop :=
  a + 1 < P.nodes.length ∧ VisibleFrom (obstacles S P) e (pathPos P a) (pathPos P (a + 1))

/-- Visibility is antitone in the obstacle set. -/
theorem visibleFrom_mono {O O' : Set Segment} (h : O ⊆ O') {e : Direction 2} {p q : Position 2}
    (hv : VisibleFrom O' e p q) : VisibleFrom O e p q :=
  fun s hs x hx => hv s (h hs) x hx

theorem pathObstacles_subset (P : TypedPath 2 S.glue.interactionLaw) :
    pathObstacles (positionPath P) ⊆ obstacles S P :=
  Set.subset_union_left.trans Set.subset_union_left

/-- Repaired visibility implies visibility against the bonds of `P` alone. -/
theorem GlueVisible.path {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {a : ℕ} {e : Direction 2}
    (h : GlueVisible S P a e) :
    VisibleFrom (pathObstacles (positionPath P)) e (pathPos P a) (pathPos P (a + 1)) :=
  visibleFrom_mono (pathObstacles_subset S P) h.2

end Obstacles

section Micro

/-- The contiguous slice `L[s..s+len]` of a lattice path. -/
def pathSlice (L : LatticePath 2) (s len : ℕ) (h : s + len < L.vertices.length) :
    LatticePath 2 where
  vertices := (L.vertices.drop s).take (len + 1)
  ne_nil := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  chain := (L.chain.drop s).take (len + 1)
  nodup := (L.nodup.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)

theorem pathSlice_length (L : LatticePath 2) (s len : ℕ) (h : s + len < L.vertices.length) :
    (pathSlice L s len h).vertices.length = len + 1 := by
  simp only [pathSlice, List.length_take, List.length_drop]
  omega

theorem pathSlice_len (L : LatticePath 2) (s len : ℕ) (h : s + len < L.vertices.length) :
    MicroPath.len (pathSlice L s len h) = len := by
  unfold MicroPath.len; rw [pathSlice_length]; omega

theorem pathSlice_pt (L : LatticePath 2) (s len : ℕ) (h : s + len < L.vertices.length)
    {t : ℕ} (ht : t ≤ len) : MicroPath.pt (pathSlice L s len h) t = MicroPath.pt L (s + t) := by
  unfold MicroPath.pt
  rw [LatticePath.vertexAt_eq _ (by rw [pathSlice_length]; omega),
    LatticePath.vertexAt_eq _ (by omega)]
  simp [pathSlice]

theorem microWalk_length (L : LatticePath 2) :
    (microWalk L).vertices.length = 4 * (L.vertices.length - 1) + 1 := by
  simp [microWalk]

theorem segPt_two (A B : Position 2) : segPt A B 2 = scale4Midpoint A B := by
  simp only [segPt, scale4Midpoint, Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-- Point `k ≤ 4` of glue `c` on the micro walk. -/
theorem microWalk_glue (L : LatticePath 2) {c : ℕ} (hc : c + 1 < L.vertices.length) {k : ℕ}
    (hk : k ≤ 4) :
    MicroPath.pt (microWalk L) (4 * c + k) = segPt (L.vertexAt c) (L.vertexAt (c + 1)) k :=
  (e1 L).2.2.1 c (by omega) k hk

/-- The midpoint of glue `c` is micro point `4c + 2`. -/
theorem microWalk_mid (L : LatticePath 2) {c : ℕ} (hc : c + 1 < L.vertices.length) :
    MicroPath.pt (microWalk L) (4 * c + 2) = scale4Midpoint (L.vertexAt c) (L.vertexAt (c + 1)) := by
  rw [microWalk_glue L hc (by norm_num), segPt_two]

/-- Every micro-walk point lies on a bond (the embedding is the union of the bonds). -/
theorem microWalk_hits (L : LatticePath 2) (hL : 2 ≤ L.vertices.length) {t : ℕ}
    (ht : t ≤ 4 * (L.vertices.length - 1)) :
    ∃ s ∈ L.bonds, SegmentHits s (MicroPath.pt (microWalk L) t) := by
  have key : ∃ c, c + 1 < L.vertices.length ∧ ∃ k ≤ 4,
      MicroPath.pt (microWalk L) t = segPt (L.vertexAt c) (L.vertexAt (c + 1)) k := by
    by_cases h : t < 4 * (L.vertices.length - 1)
    · refine ⟨t / 4, by omega, t % 4, by omega, ?_⟩
      rw [← microWalk_glue L (c := t / 4) (by omega) (k := t % 4) (by omega)]
      congr 1; omega
    · refine ⟨L.vertices.length - 2, by omega, 4, le_rfl, ?_⟩
      rw [← microWalk_glue L (c := L.vertices.length - 2) (by omega) le_rfl]
      congr 1; omega
  obtain ⟨c, hc, k, hk, e⟩ := key
  exact ⟨_, L.bond_vertexAt hc, (segmentHits_iff (L.adjacent_vertexAt hc) _).mpr ⟨k, hk, e⟩⟩

/-- The midpoint of a bond lies on that bond. -/
theorem hits_mid {A B : Position 2} (h : Adjacent A B) : SegmentHits (A, B) (scale4Midpoint A B) :=
  (segmentHits_iff h _).mpr ⟨2, by norm_num, (segPt_two A B).symm⟩

/-- A micro point with neither coordinate divisible by four lies on no unit segment. -/
theorem not_hits_of_mod {A B : Position 2} (h : Adjacent A B) {x : Point}
    (hx : ¬ (4 : ℤ) ∣ x.1) (hy : ¬ (4 : ℤ) ∣ x.2) : ¬ SegmentHits (A, B) x := by
  rw [segmentHits_iff h]
  rintro ⟨k, -, rfl⟩
  rcases segPt_cases h with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] at hx hy
  · exact hy ⟨A 1, by ring⟩
  · exact hy ⟨A 1, by ring⟩
  · exact hx ⟨A 0, by ring⟩
  · exact hx ⟨A 0, by ring⟩

/-- **A vertically visible bond is horizontal**: the open vertical ray from the midpoint of a
vertical bond runs along the bond itself. -/
theorem horizontal_of_visible {O : Set Segment} {d : AxisSign} {A B : Position 2}
    (hAB : Adjacent A B) (hmem : (A, B) ∈ O) (hv : VisibleFrom O ⟨1, d⟩ A B) : B 1 = A 1 := by
  by_contra hne
  have hray : ∀ k : ℕ, k ≤ 4 → (segPt A B k).1 = (scale4Midpoint A B).1 →
      (segPt A B k).2 = (scale4Midpoint A B).2 + d.coefficient → False := by
    intro k hk e1 e2
    apply hv (A, B) hmem (segPt A B k) ⟨1, one_pos, ?_, ?_⟩
      ((segmentHits_iff hAB _).mpr ⟨k, hk, rfl⟩)
    · rw [stepVector_vertical]; simp [e1]
    · rw [stepVector_vertical]; simp [e2]
  rcases segPt_cases hAB with ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩
  · exact hne h1
  · exact hne h1
  · rcases coeff_cases d with hc | hc
    · exact hray 3 (by norm_num) (by rw [e]; simp [scale4Midpoint, h0]; ring)
        (by rw [e, hc]; simp [scale4Midpoint, h1]; ring)
    · exact hray 1 (by norm_num) (by rw [e]; simp [scale4Midpoint, h0]; ring)
        (by rw [e, hc]; simp [scale4Midpoint, h1]; ring)
  · rcases coeff_cases d with hc | hc
    · exact hray 1 (by norm_num) (by rw [e]; simp [scale4Midpoint, h0]; ring)
        (by rw [e, hc]; simp [scale4Midpoint, h1]; ring)
    · exact hray 3 (by norm_num) (by rw [e]; simp [scale4Midpoint, h0]; ring)
        (by rw [e, hc]; simp [scale4Midpoint, h1]; ring)

/-- Two bonds of a simple lattice path with the same midpoint are the same bond. -/
theorem mid_inj (L : LatticePath 2) {a b : ℕ} (ha : a + 1 < L.vertices.length)
    (hb : b + 1 < L.vertices.length)
    (h : scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1)) =
      scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1))) : a = b := by
  have e0 := congrArg Prod.fst h
  have e1 := congrArg Prod.snd h
  simp only [scale4Midpoint] at e0 e1
  have inj := fun s t (hs : s < L.vertices.length) (ht : t < L.vertices.length) (h0 : _) (h1 : _) =>
    L.vertexAt_inj hs ht (position2_ext h0 h1)
  rcases adjacent_coords (L.adjacent_vertexAt ha) with ⟨a0, a1⟩ | ⟨a0, a1⟩ | ⟨a0, a1⟩ | ⟨a0, a1⟩ <;>
  rcases adjacent_coords (L.adjacent_vertexAt hb) with ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩ <;>
  first
  | (have := inj a b (by omega) (by omega) (by omega) (by omega); omega)
  | (have := inj a (b + 1) (by omega) hb (by omega) (by omega)
     have := inj (a + 1) b ha (by omega) (by omega) (by omega); omega)

/-- The general open-ray form of a cut tail: the start tail lies on the open ray from the core
start in direction `⟨1, d0⟩`. -/
theorem onRay0_onOpenRay (κ : TwoEndedCut) {p : Point} (h : κ.OnRay0 p) :
    OnOpenRay (κ.core.pt 0) ⟨1, κ.d0⟩ p := by
  obtain ⟨n, hn, rfl⟩ := h
  refine ⟨n, by omega, ?_, ?_⟩ <;> rw [stepVector_vertical] <;>
    simp [TwoEndedCut.ray0Pt, TwoEndedCut.X0, TwoEndedCut.y0] <;> ring

/-- The end tail lies on the open ray from the core end in direction `⟨1, d1⟩`. -/
theorem onRay1_onOpenRay (κ : TwoEndedCut) {p : Point} (h : κ.OnRay1 p) :
    OnOpenRay (κ.core.pt κ.m) ⟨1, κ.d1⟩ p := by
  obtain ⟨n, hn, rfl⟩ := h
  refine ⟨n, by omega, ?_, ?_⟩ <;> rw [stepVector_vertical] <;>
    simp [TwoEndedCut.ray1Pt, TwoEndedCut.X1, TwoEndedCut.y1] <;> ring

/-- Points of an open vertical ray, in coordinates. -/
theorem onOpenRay_vert_iff (m x : Point) (d : AxisSign) :
    OnOpenRay m ⟨1, d⟩ x ↔ x.1 = m.1 ∧ 0 < d.coefficient * (x.2 - m.2) := by
  unfold OnOpenRay
  rw [stepVector_vertical]
  simp only [mul_zero, add_zero]
  rcases coeff_cases d with hc | hc <;> rw [hc] <;> constructor
  · rintro ⟨k, hk, h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.2 - m.2, by omega, h1, by omega⟩
  · rintro ⟨k, hk, h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨m.2 - x.2, by omega, h1, by omega⟩

theorem onOpenRay_south_iff (m x : Point) : OnOpenRay m south x ↔ x.1 = m.1 ∧ x.2 < m.2 := by
  rw [show south = ⟨1, .negative⟩ from rfl, onOpenRay_vert_iff,
    show AxisSign.negative.coefficient = -1 from rfl]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem onOpenRay_north_iff (m x : Point) : OnOpenRay m north x ↔ x.1 = m.1 ∧ m.2 < x.2 := by
  rw [show north = ⟨1, .positive⟩ from rfl, onOpenRay_vert_iff,
    show AxisSign.positive.coefficient = 1 from rfl]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

variable (L : LatticePath 2) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 < L.vertices.length)

/-- The micro core `E[L]` from the midpoint of glue `a` to the midpoint of glue `b`. -/
def glueCore : MicroPath :=
  pathSlice (microWalk L) (4 * a + 2) (4 * (b - a)) (by rw [microWalk_length]; omega)

theorem glueCore_len : MicroPath.len (glueCore L hab hb) = 4 * (b - a) := pathSlice_len _ _ _ _

theorem glueCore_pt {t : ℕ} (ht : t ≤ 4 * (b - a)) :
    MicroPath.pt (glueCore L hab hb) t = MicroPath.pt (microWalk L) (4 * a + 2 + t) :=
  pathSlice_pt _ _ _ _ ht

theorem glueCore_pt_zero :
    MicroPath.pt (glueCore L hab hb) 0 = scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1)) := by
  rw [glueCore_pt L hab hb (Nat.zero_le _), add_zero, microWalk_mid L (by omega)]

theorem glueCore_pt_len :
    MicroPath.pt (glueCore L hab hb) (MicroPath.len (glueCore L hab hb)) =
      scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1)) := by
  rw [glueCore_len, glueCore_pt L hab hb le_rfl, show 4 * a + 2 + 4 * (b - a) = 4 * b + 2 by omega,
    microWalk_mid L hb]

theorem glueCore_cover :
    ∀ i ≤ MicroPath.len (glueCore L hab hb),
      ∃ s ∈ pathObstacles L, SegmentHits s (MicroPath.pt (glueCore L hab hb) i) := by
  intro i hi
  rw [glueCore_len] at hi
  rw [glueCore_pt L hab hb hi]
  exact microWalk_hits L (by omega) (by omega)

/-- **The glue cut** (G1.0 instance): core `E[L]` between the midpoints of glues `a ≤ b`,
start tail in direction `⟨1, d0⟩` from glue `a`, end tail in direction `⟨1, d1⟩` from glue `b`;
the clearance fields come from the visibility of the two glues against the bonds of `L`. -/
def glueCut (d0 d1 : AxisSign)
    (hv0 : VisibleFrom (pathObstacles L) ⟨1, d0⟩ (L.vertexAt a) (L.vertexAt (a + 1)))
    (hv1 : VisibleFrom (pathObstacles L) ⟨1, d1⟩ (L.vertexAt b) (L.vertexAt (b + 1)))
    (hnd : a = b → d0 ≠ d1) : TwoEndedCut where
  core := glueCore L hab hb
  d0 := d0
  d1 := d1
  start_clear := (e3_cut_clearance _ d0 d1 hv0 hv1 (glueCore_pt_zero L hab hb)
    (glueCore_pt_len L hab hb) (glueCore_cover L hab hb)).1
  end_clear := (e3_cut_clearance _ d0 d1 hv0 hv1 (glueCore_pt_zero L hab hb)
    (glueCore_pt_len L hab hb) (glueCore_cover L hab hb)).2
  nondegenerate := fun h => hnd (by rw [glueCore_len] at h; omega)

variable {L hab hb}

variable {d0 d1 : AxisSign}
  {hv0 : VisibleFrom (pathObstacles L) ⟨1, d0⟩ (L.vertexAt a) (L.vertexAt (a + 1))}
  {hv1 : VisibleFrom (pathObstacles L) ⟨1, d1⟩ (L.vertexAt b) (L.vertexAt (b + 1))}
  {hnd : a = b → d0 ≠ d1}

theorem glueCut_m : (glueCut L hab hb d0 d1 hv0 hv1 hnd).m = 4 * (b - a) := glueCore_len L hab hb

theorem glueCut_start : (glueCut L hab hb d0 d1 hv0 hv1 hnd).core.pt 0 =
    scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1)) := glueCore_pt_zero L hab hb

theorem glueCut_end : (glueCut L hab hb d0 d1 hv0 hv1 hnd).core.pt
    (glueCut L hab hb d0 d1 hv0 hv1 hnd).m = scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1)) :=
  glueCore_pt_len L hab hb

/-- **Cut points of the glue cut**: a micro-walk point with index in `[4a+2, 4b+2]`, or a point
of the open tail from the midpoint of glue `a` (direction `⟨1,d0⟩`) or of glue `b`
(direction `⟨1,d1⟩`). -/
theorem glueCut_onCut {p : Point} (h : (glueCut L hab hb d0 d1 hv0 hv1 hnd).OnCut p) :
    (∃ t, 4 * a + 2 ≤ t ∧ t ≤ 4 * b + 2 ∧ MicroPath.pt (microWalk L) t = p) ∨
      OnOpenRay (scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1))) ⟨1, d0⟩ p ∨
      OnOpenRay (scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1))) ⟨1, d1⟩ p := by
  rcases ((glueCut L hab hb d0 d1 hv0 hv1 hnd).onCut_iff p).mp h with ⟨i, hi, rfl⟩ | h0 | h1
  · left
    have hi' : i ≤ 4 * (b - a) := by rw [glueCut_m] at hi; exact hi
    exact ⟨4 * a + 2 + i, by omega, by omega, (glueCore_pt L hab hb hi').symm⟩
  · right; left
    have := onRay0_onOpenRay _ h0
    rwa [glueCut_start] at this
  · right; right
    have := onRay1_onOpenRay _ h1
    rwa [glueCut_end] at this

/-- The first step of the end tail is an oriented cut step. -/
theorem glueCut_endStep :
    (glueCut L hab hb d0 d1 hv0 hv1 hnd).IsCutStep
      (scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1)))
      ((scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1))).1,
        (scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1))).2 + d1.coefficient) := by
  have e : (glueCut L hab hb d0 d1 hv0 hv1 hnd).core.pt (glueCut L hab hb d0 d1 hv0 hv1 hnd).m =
      scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1)) := glueCut_end
  refine ⟨(glueCut L hab hb d0 d1 hv0 hv1 hnd).m, ?_, ?_⟩
  · rw [TwoEndedCut.cutPt_nat le_rfl]; exact e
  · rw [TwoEndedCut.cutPt_ray1 _ (by omega)]
    have hd : (glueCut L hab hb d0 d1 hv0 hv1 hnd).d1 = d1 := rfl
    simp only [TwoEndedCut.X1, TwoEndedCut.y1, e, hd]
    congr 1
    ring

end Micro

section Escape

open TwoEndedCut in
/-- **Escape lemma** (row 13 core).  Let `a < b` be glues of a simple lattice path, both
visible from the south against its bonds, and let the last glue be visible from the north.
If glue `b` points east, the glue column of `a` is at most that of `b`; if glue `b` points
west, the glue column of `b` is strictly less than that of `a`. -/
theorem escape (L : LatticePath 2) {a b : ℕ} (hab : a < b) (hb : b + 1 < L.vertices.length)
    (hva : VisibleFrom (pathObstacles L) south (L.vertexAt a) (L.vertexAt (a + 1)))
    (hvb : VisibleFrom (pathObstacles L) south (L.vertexAt b) (L.vertexAt (b + 1)))
    (hvl : VisibleFrom (pathObstacles L) north (L.vertexAt (L.vertices.length - 2))
      (L.vertexAt (L.vertices.length - 1))) :
    ((L.vertexAt (b + 1)) 0 = (L.vertexAt b) 0 + 1 →
        (scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1))).1 ≤
          (scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1))).1) ∧
      ((L.vertexAt (b + 1)) 0 = (L.vertexAt b) 0 - 1 →
        (scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1))).1 <
          (scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1))).1) := by
  -- notation
  obtain ⟨M, hM⟩ : ∃ M, L.vertices.length = M + 1 := ⟨L.vertices.length - 1, by omega⟩
  have hM1 : b + 1 ≤ M := by omega
  have hL2 : 2 ≤ L.vertices.length := by omega
  have hlast1 : L.vertices.length - 1 = M := by omega
  have hlast2 : L.vertices.length - 2 = M - 1 := by omega
  rw [hlast1, hlast2] at hvl
  set W := microWalk L with hW
  have hWlen : MicroPath.len W = 4 * M := by
    unfold MicroPath.len; rw [hW, microWalk_length]; omega
  obtain ⟨ga, hga⟩ : ∃ g, g = scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1)) := ⟨_, rfl⟩
  obtain ⟨gb, hgb⟩ : ∃ g, g = scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1)) := ⟨_, rfl⟩
  obtain ⟨gl, hgl⟩ : ∃ g, g = scale4Midpoint (L.vertexAt (M - 1)) (L.vertexAt M) := ⟨_, rfl⟩
  rw [← hga, ← hgb]
  set κ := glueCut L hab.le hb .negative .negative hva hvb (fun h => absurd h hab.ne) with hκ
  have Wbond : ∀ t ≤ 4 * M, ∃ s ∈ L.bonds, SegmentHits s (W.pt t) :=
    fun t ht => microWalk_hits L hL2 (by omega)
  have Winj : ∀ t t', t ≤ 4 * M → t' ≤ 4 * M → W.pt t = W.pt t' → t = t' :=
    fun t t' ht ht' h => (e4_micro L).2.2.2 t t' (by omega) (by omega) h
  have hbondA : Adjacent (L.vertexAt a) (L.vertexAt (a + 1)) := L.adjacent_vertexAt (by omega)
  have hbondB : Adjacent (L.vertexAt b) (L.vertexAt (b + 1)) := L.adjacent_vertexAt hb
  have hM' : M - 1 + 1 = M := by omega
  have hbondL : Adjacent (L.vertexAt (M - 1)) (L.vertexAt M) := by
    have := L.adjacent_vertexAt (s := M - 1) (by omega)
    rwa [hM'] at this
  have memL : (L.vertexAt (M - 1), L.vertexAt M) ∈ L.bonds := by
    have := L.bond_vertexAt (s := M - 1) (by omega)
    rwa [hM'] at this
  -- the last glue is horizontal
  have hlh := horizontal_of_visible hbondL memL hvl
  -- coordinates
  have hga1 : ga.1 = 2 * ((L.vertexAt a) 0 + (L.vertexAt (a + 1)) 0) := by rw [hga]; rfl
  have hgb1 : gb.1 = 2 * ((L.vertexAt b) 0 + (L.vertexAt (b + 1)) 0) := by rw [hgb]; rfl
  have hgb2 : gb.2 = 2 * ((L.vertexAt b) 1 + (L.vertexAt (b + 1)) 1) := by rw [hgb]; rfl
  have hgl1 : gl.1 = 2 * ((L.vertexAt (M - 1)) 0 + (L.vertexAt M) 0) := by rw [hgl]; rfl
  have hgl2 : gl.2 = 4 * (L.vertexAt (M - 1)) 1 := by
    rw [hgl]; simp only [scale4Midpoint]; rw [hlh]; ring
  -- (F1) micro points after glue b are off the cut
  have off1 : ∀ t, 4 * b + 2 < t → t ≤ 4 * M → ¬κ.OnCut (W.pt t) := by
    intro t ht1 ht2 hon
    rcases glueCut_onCut hon with ⟨t', h1, h2, he⟩ | hr | hr
    · have := Winj t' t (by omega) ht2 he; omega
    · obtain ⟨s, hs, hhit⟩ := Wbond t ht2
      exact hva s hs _ hr hhit
    · obtain ⟨s, hs, hhit⟩ := Wbond t ht2
      exact hvb s hs _ hr hhit
  -- (F2) the north ray of the last glue is off the cut
  have ga_hit : SegmentHits (L.vertexAt a, L.vertexAt (a + 1)) ga := hga ▸ hits_mid hbondA
  have gb_hit : SegmentHits (L.vertexAt b, L.vertexAt (b + 1)) gb := hgb ▸ hits_mid hbondB
  have memA : (L.vertexAt a, L.vertexAt (a + 1)) ∈ pathObstacles L := L.bond_vertexAt (by omega)
  have memB : (L.vertexAt b, L.vertexAt (b + 1)) ∈ pathObstacles L := L.bond_vertexAt hb
  have hneg : AxisSign.negative.coefficient = -1 := rfl
  have offN : ∀ r : ℤ, 1 ≤ r → ¬κ.OnCut (gl.1, gl.2 + r) := by
    intro r hr hon
    rcases glueCut_onCut hon with ⟨t', h1, h2, he⟩ | h | h
    · obtain ⟨s, hs, hhit⟩ := Wbond t' (by omega)
      rw [he] at hhit
      refine hvl s hs _ ((onOpenRay_north_iff _ _).mpr ⟨?_, ?_⟩) hhit <;> rw [← hgl] <;>
        dsimp only <;> omega
    · rw [onOpenRay_vert_iff, ← hga, hneg] at h
      dsimp only at h
      exact hvl _ memA ga ((onOpenRay_north_iff _ _).mpr ⟨by rw [← hgl]; omega,
        by rw [← hgl]; omega⟩) ga_hit
    · rw [onOpenRay_vert_iff, ← hgb, hneg] at h
      dsimp only at h
      exact hvl _ memB gb ((onOpenRay_north_iff _ _).mpr ⟨by rw [← hgl]; omega,
        by rw [← hgl]; omega⟩) gb_hit
  -- coordinates of the end of the path
  have hsx : (L.vertexAt M) 0 = (L.vertexAt (M - 1)) 0 + 1 ∨
      (L.vertexAt M) 0 = (L.vertexAt (M - 1)) 0 - 1 := by
    rcases adjacent_coords hbondL with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl h0
    · exact Or.inr h0
    · omega
    · omega
  obtain ⟨q3, hq3⟩ : ∃ q, q = W.pt (4 * M - 1) := ⟨_, rfl⟩
  have hq3c : q3.1 = 4 * (L.vertexAt (M - 1)) 0 + 3 * ((L.vertexAt M) 0 - (L.vertexAt (M - 1)) 0) ∧
      q3.2 = 4 * (L.vertexAt (M - 1)) 1 := by
    have e : q3 = segPt (L.vertexAt (M - 1)) (L.vertexAt M) 3 := by
      rw [hq3, hW, show 4 * M - 1 = 4 * (M - 1) + 3 by omega,
        microWalk_glue L (c := M - 1) (by omega) (by norm_num), hM']
    rw [e]; simp only [segPt]; push_cast
    exact ⟨by ring, by rw [hlh]; ring⟩
  obtain ⟨p1, hp1⟩ : ∃ p : Point, p = (q3.1, q3.2 + 1) := ⟨_, rfl⟩
  have offP1 : ¬κ.OnCut p1 := by
    intro hon
    rcases glueCut_onCut hon with ⟨t', h1, h2, he⟩ | h | h
    · obtain ⟨s, hs, hhit⟩ := Wbond t' (by omega)
      rw [he] at hhit
      refine not_hits_of_mod (L.adjacent_of_mem_bonds hs) ?_ ?_ hhit <;>
        rw [hp1] <;> dsimp only <;> simp only [hq3c.1, hq3c.2] <;> omega
    · rw [onOpenRay_vert_iff, ← hga] at h
      have h1 := h.1
      rw [hp1] at h1; dsimp only at h1
      omega
    · rw [onOpenRay_vert_iff, ← hgb] at h
      have h1 := h.1
      rw [hp1] at h1; dsimp only at h1
      omega
  -- far north: parity zero
  obtain ⟨B, hBy⟩ : ∃ B : ℤ, ∀ i ≤ κ.m, (κ.core.pt i).2 ≤ B := by
    refine ⟨∑ i ∈ Finset.range (κ.m + 1), |(κ.core.pt i).2|, fun i hi => ?_⟩
    calc (κ.core.pt i).2 ≤ |(κ.core.pt i).2| := le_abs_self _
      _ ≤ _ := Finset.single_le_sum (f := fun i => |(κ.core.pt i).2|)
            (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℕ, 1 ≤ R ∧ B < gl.2 + R :=
    ⟨(B - gl.2).toNat + 1, by omega, by have := Int.self_le_toNat (B - gl.2); push_cast; omega⟩
  have hfar : κ.pointParity (gl.1, gl.2 + R) = 0 := by
    show κ.sideParity (gl.1, gl.2 + R) = 0
    rw [κ.sideParity_above _ (fun i hi => by have := hBy i hi; dsimp only; omega)]
    rw [TwoEndedCut.ind_false _ (fun h => by cases h.1),
      TwoEndedCut.ind_false _ (fun h => by cases h.1)]
    rfl
  -- the chain of parities
  have chain1 : κ.pointParity q3 = κ.pointParity (W.pt (4 * b + 3)) := by
    have := κ.pointParity_walk (fun n => W.pt (4 * b + 3 + n)) (4 * M - 1 - (4 * b + 3))
      (fun i hi => W.pt_unitStep (by rw [hWlen]; omega))
      (fun i hi => off1 _ (by omega) (by omega)) _ le_rfl
    simp only [add_zero] at this
    rwa [show 4 * b + 3 + (4 * M - 1 - (4 * b + 3)) = 4 * M - 1 by omega, ← hq3] at this
  have offq3 : ¬κ.OnCut q3 := hq3 ▸ off1 _ (by omega) (by omega)
  have chain2 : κ.pointParity q3 = κ.pointParity p1 :=
    κ.g1_5.2.2 _ _ (by rw [hp1]; unfold UnitStep; dsimp only; omega) offq3 offP1
  have chain3 : κ.pointParity p1 = κ.pointParity (gl.1, gl.2 + 1) :=
    κ.g1_5.2.2 _ _ (by rw [hp1]; unfold UnitStep; dsimp only; rw [hq3c.1, hq3c.2, hgl1, hgl2]; omega)
      offP1 (offN 1 le_rfl)
  have chain4 : κ.pointParity (gl.1, gl.2 + R) = κ.pointParity (gl.1, gl.2 + 1) := by
    have := κ.pointParity_walk (fun n => (gl.1, gl.2 + 1 + n)) (R - 1)
      (fun i hi => by unfold UnitStep; dsimp only; push_cast; omega)
      (fun i hi => by have := offN (1 + (i : ℤ)) (by omega); rwa [← add_assoc] at this) _ le_rfl
    simp only [Nat.cast_zero, add_zero] at this
    rwa [show (gl.2 + 1 + ((R - 1 : ℕ) : ℤ)) = gl.2 + R by
      rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
  have hq4 : κ.pointParity (W.pt (4 * b + 3)) = 0 := by
    rw [← chain1, chain2, chain3, ← chain4, hfar]
  -- the local side of the micro point after glue b
  have hq4c : W.pt (4 * b + 3) = segPt (L.vertexAt b) (L.vertexAt (b + 1)) 3 :=
    microWalk_glue L hb (by norm_num)
  have hstep := κ.g1_8.1 _ _ (glueCut_endStep (hv0 := hva) (hv1 := hvb)
    (hnd := fun h => absurd h hab.ne))
  rw [← hgb, hneg] at hstep
  have hX0 : κ.X0 = ga.1 := by rw [hga]; exact congrArg Prod.fst glueCut_start
  have hX1 : κ.X1 = gb.1 := by rw [hgb]; exact congrArg Prod.fst glueCut_end
  have hlv : κ.leftValue = ind (gb.1 < ga.1) := by
    rw [κ.g1_7.2.2.2.2.2.1 ⟨rfl, rfl⟩, hX0, hX1]
  have hoff4 := off1 (4 * b + 3) (by omega) (by omega)
  have hy : ∀ (h : (L.vertexAt (b + 1)) 0 ≠ (L.vertexAt b) 0),
      (L.vertexAt (b + 1)) 1 = (L.vertexAt b) 1 := by
    intro h
    rcases adjacent_coords hbondB with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  constructor
  · intro heast
    have hy' := hy (by omega)
    have hlc : leftCell gb (gb.1, gb.2 + -1) = (gb.1, gb.2 - 1) := by
      unfold leftCell
      rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
        if_neg (by dsimp only; omega)]
    have hinc : CellIncident (W.pt (4 * b + 3)) (gb.1, gb.2 - 1) := by
      rw [hq4c]; simp only [CellIncident, segPt]; push_cast
      rw [hgb1, hgb2]; omega
    have := κ.g1_5.2.1 _ hoff4 _ hinc
    rw [hq4, ← hlc, hstep.1, hlv] at this
    by_contra hlt
    rw [(TwoEndedCut.ind_eq_one_iff _).mpr (lt_of_not_ge hlt)] at this
    exact absurd this (by decide)
  · intro hwest
    have hy' := hy (by omega)
    have hrc : rightCell gb (gb.1, gb.2 + -1) = (gb.1 - 1, gb.2 - 1) := by
      unfold rightCell
      rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
        if_neg (by dsimp only; omega)]
    have hinc : CellIncident (W.pt (4 * b + 3)) (gb.1 - 1, gb.2 - 1) := by
      rw [hq4c]; simp only [CellIncident, segPt]; push_cast
      rw [hgb1, hgb2]; omega
    have := κ.g1_5.2.1 _ hoff4 _ hinc
    rw [hq4, ← hrc, hstep.2, hlv] at this
    by_contra hlt
    rw [TwoEndedCut.ind_false _ hlt] at this
    exact absurd this (by decide)

/-- **Two south-visible glues never share a glue column** (S05 repaired reason, mrw. 695–697):
the lower one blocks the open south ray of the upper one, and two glues on one row and one
glue column are the same bond. -/
theorem south_visible_column_ne (L : LatticePath 2) {a b : ℕ} (ha : a + 1 < L.vertices.length)
    (hb : b + 1 < L.vertices.length)
    (hva : VisibleFrom (pathObstacles L) south (L.vertexAt a) (L.vertexAt (a + 1)))
    (hvb : VisibleFrom (pathObstacles L) south (L.vertexAt b) (L.vertexAt (b + 1)))
    (hcol : (scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1))).1 =
      (scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1))).1) : a = b := by
  have hA := L.adjacent_vertexAt ha
  have hB := L.adjacent_vertexAt hb
  have memA : (L.vertexAt a, L.vertexAt (a + 1)) ∈ pathObstacles L := L.bond_vertexAt ha
  have memB : (L.vertexAt b, L.vertexAt (b + 1)) ∈ pathObstacles L := L.bond_vertexAt hb
  have yA := horizontal_of_visible hA memA hva
  have yB := horizontal_of_visible hB memB hvb
  rcases lt_trichotomy ((L.vertexAt a) 1) ((L.vertexAt b) 1) with hlt | heq | hgt
  · exfalso
    exact hvb _ memA _ ((onOpenRay_south_iff _ _).mpr ⟨hcol,
      by simp only [scale4Midpoint]; omega⟩) (hits_mid hA)
  · exact mid_inj L ha hb (Prod.ext hcol (by simp only [scale4Midpoint]; omega))
  · exfalso
    exact hva _ memB _ ((onOpenRay_south_iff _ _).mpr ⟨hcol.symm,
      by simp only [scale4Midpoint]; omega⟩) (hits_mid hB)

/-- **Lemma 2.3 on a lattice path** (row 13; mrw. 625–671, X12 repaired).  Let the last glue
be visible from the north and glues `i`, `j` from the south (against the bonds of `L`).  If
glue `i` points east and `x_i < x_j`, then `i < j` and glue `j` points east; if glue `i` points
west and `x_i > x_j`, then `i < j` and glue `j` points west. -/
theorem lemma23_lattice (L : LatticePath 2) {i j : ℕ} (hi : i + 1 < L.vertices.length)
    (hj : j + 1 < L.vertices.length)
    (hvl : VisibleFrom (pathObstacles L) north (L.vertexAt (L.vertices.length - 2))
      (L.vertexAt (L.vertices.length - 1)))
    (hvi : VisibleFrom (pathObstacles L) south (L.vertexAt i) (L.vertexAt (i + 1)))
    (hvj : VisibleFrom (pathObstacles L) south (L.vertexAt j) (L.vertexAt (j + 1))) :
    ((L.vertexAt (i + 1)) 0 = (L.vertexAt i) 0 + 1 → (L.vertexAt i) 0 < (L.vertexAt j) 0 →
        i < j ∧ (L.vertexAt (j + 1)) 0 = (L.vertexAt j) 0 + 1) ∧
      ((L.vertexAt (i + 1)) 0 = (L.vertexAt i) 0 - 1 → (L.vertexAt j) 0 < (L.vertexAt i) 0 →
        i < j ∧ (L.vertexAt (j + 1)) 0 = (L.vertexAt j) 0 - 1) := by
  have hI := L.adjacent_vertexAt hi
  have hJ := L.adjacent_vertexAt hj
  have yJ := horizontal_of_visible hJ (L.bond_vertexAt hj) hvj
  have hJx : (L.vertexAt (j + 1)) 0 = (L.vertexAt j) 0 + 1 ∨
      (L.vertexAt (j + 1)) 0 = (L.vertexAt j) 0 - 1 := by
    rcases adjacent_coords hJ with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  have col := south_visible_column_ne L hi hj hvi hvj
  have col' := south_visible_column_ne L hj hi hvj hvi
  simp only [scale4Midpoint] at col col'
  constructor
  · intro heast hx
    have hij : i < j := by
      by_contra hc
      have hji : j < i := by
        rcases Nat.lt_or_ge j i with h | h
        · exact h
        · exfalso; have : i = j := by omega
          subst this; omega
      have := (escape L hji hi hvj hvi hvl).1 heast
      simp only [scale4Midpoint] at this
      have := col (by omega)
      omega
    refine ⟨hij, ?_⟩
    rcases hJx with h | h
    · exact h
    · have := (escape L hij hj hvi hvj hvl).2 h
      simp only [scale4Midpoint] at this
      omega
  · intro hwest hx
    have hij : i < j := by
      by_contra hc
      have hji : j < i := by
        rcases Nat.lt_or_ge j i with h | h
        · exact h
        · exfalso; have : i = j := by omega
          subst this; omega
      have := (escape L hji hi hvj hvi hvl).2 hwest
      simp only [scale4Midpoint] at this
      omega
    refine ⟨hij, ?_⟩
    rcases hJx with h | h
    · have := (escape L hij hj hvi hvj hvl).1 h
      simp only [scale4Midpoint] at this
      have := col (by omega)
      omega
    · exact h

end Escape

section Lemma23

variable [DecidableEq Label] (S : System 2 Label)

/-- Repaired visibility read on the position path. -/
theorem GlueVisible.lattice {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {a : ℕ}
    {e : Direction 2} (h : GlueVisible S P a e) :
    VisibleFrom (pathObstacles (positionPath P)) e ((positionPath P).vertexAt a)
      ((positionPath P).vertexAt (a + 1)) := by
  rw [positionPath_vertexAt P (by have := h.1; omega), positionPath_vertexAt P h.1]
  exact h.path

/-- **Row 13 — Lemma 2.3** (mrw. 625–671, repaired: S02 obstacle set `O(P,σ)`, S03 open rays,
X12 the terminal `b = k` step).  Let the last glue of `P` be visible from the north, and let
`glue(P_i P_{i+1})` and `glue(P_j P_{j+1})` be visible from the south.  If `glue(P_i P_{i+1})`
points east and `x_{P_i} < x_{P_j}`, then `i < j` and `glue(P_j P_{j+1})` points east.
Producibility of `P` is not used: the statement holds for every typed path. -/
theorem lemma23_east (P : TypedPath 2 S.glue.interactionLaw) {i j : ℕ}
    (hlast : GlueVisible S P (P.nodes.length - 2) north)
    (hvi : GlueVisible S P i south) (hvj : GlueVisible S P j south)
    (hei : GluePoints P i east) (hx : pathPos P i 0 < pathPos P j 0) :
    i < j ∧ GluePoints P j east := by
  have hlen := positionPath_length P
  have hl := hlast.lattice
  rw [show P.nodes.length - 2 + 1 = (positionPath P).vertices.length - 1 by
      have := hlast.1; omega,
    show P.nodes.length - 2 = (positionPath P).vertices.length - 2 by omega] at hl
  have h := (lemma23_lattice (positionPath P) (by rw [hlen]; exact hvi.1)
    (by rw [hlen]; exact hvj.1) hl hvi.lattice hvj.lattice).1
  rw [positionPath_vertexAt P hvi.1, positionPath_vertexAt P (by have := hvi.1; omega),
    positionPath_vertexAt P hvj.1, positionPath_vertexAt P (by have := hvj.1; omega)] at h
  obtain ⟨hij, hj⟩ := h ((gluePoints_east_iff P i).mp hei).2.1 hx
  refine ⟨hij, (gluePoints_east_iff P j).mpr ⟨hvj.1, hj, ?_⟩⟩
  have := horizontal_of_visible (pathPos_adjacent P hvj.1) (bond_mem P hvj.1) hvj.path
  exact this

end Lemma23

end MRW20

end Tile



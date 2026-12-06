-- Prove2me | Definitions.hex_80.hex_10.Def_Tile_Geometry_Planar_Embedding
-- name    : Tile_Geometry_Planar_Embedding
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:23:18.655304+00:00
-- url     : https://prove2.me/theorems/80105f6e-28af-4959-a63c-331bd7d7b14c
-- title:
--   Tile.Geometry.Planar.Embedding
-- statement:
--   Embedding a tile path in the microgrid.
--
--   Definition layer of module `Tile.Geometry.Planar.Embedding` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Planar/Embedding.lean

import Definitions.hex_e4.hex_1a.Def_Tile_Geometry_Planar_TwoEndedCut
import Definitions.hex_d8.hex_8c.Def_Tile_Geometry_Planar_Turn

namespace Tile

namespace Geometry

namespace Planar

/-- A microgrid point read as a planar position (inverse of `Point.ofPosition`). -/
def Point.toPosition (p : Point) : Position 2 := ![p.1, p.2]

theorem ofPosition_toPosition (p : Point) : Point.ofPosition (Point.toPosition p) = p := by
  simp [Point.ofPosition, Point.toPosition]

theorem toPosition_injective : Function.Injective Point.toPosition := fun a b h => by
  have := congrArg Point.ofPosition h
  rwa [ofPosition_toPosition, ofPosition_toPosition] at this

theorem adjacent_toPosition {p q : Point} (h : UnitStep p q) :
    Adjacent (Point.toPosition p) (Point.toPosition q) :=
  unitStep_ofPosition_iff.mp (by rwa [ofPosition_toPosition, ofPosition_toPosition])

/-- **E2.** The raw canonical micro-sequence of a simple tile path is injective on `0 ≤ t ≤ 4M`
(`M = P.vertices.length - 1`). -/
theorem walkPt_injective (P : LatticePath 2) {t t' : ℕ} (ht : t ≤ 4 * (P.vertices.length - 1))
    (ht' : t' ≤ 4 * (P.vertices.length - 1))
    (h : walkPt P.vertexAt 0 t = walkPt P.vertexAt 0 t') : t = t' := by
  have hlen : 0 < P.vertices.length := List.length_pos_iff.mpr P.ne_nil
  have bond : ∀ n, n < P.vertices.length - 1 →
      Adjacent (P.vertexAt n) (P.vertexAt (n + 1)) := fun n hn =>
    P.adjacent_vertexAt (by omega)
  have hv : ∀ s s' : ℕ, s ≤ P.vertices.length - 1 → s' ≤ P.vertices.length - 1 →
      P.vertexAt s = P.vertexAt s' → s = s' := fun s s' hs hs' h =>
    P.vertexAt_inj (by omega) (by omega) h
  -- the endpoint is not an interior point
  have hend : ∀ u : ℕ, u < 4 * (P.vertices.length - 1) →
      walkPt P.vertexAt 0 u ≠ walkPt P.vertexAt 0 (4 * (P.vertices.length - 1)) := by
    intro u hu h
    rw [walkPt_of_mod (p := P.vertexAt) (b := 0) (n := 4 * (P.vertices.length - 1))
      (by omega)] at h
    unfold walkPt at h
    have hn : (0 + u / 4) < P.vertices.length - 1 := by omega
    have := segPt_tile (bond _ hn) (Nat.mod_lt _ (by norm_num))
      (c := P.vertexAt (0 + 4 * (P.vertices.length - 1) / 4) 0)
      (r := P.vertexAt (0 + 4 * (P.vertices.length - 1) / 4) 1) (by simpa [scale4Position] using h)
    have h2 := hv (0 + u / 4) (0 + 4 * (P.vertices.length - 1) / 4) (by omega) (by omega)
      (position2_ext this.2.1 this.2.2)
    omega
  by_cases h1 : t < 4 * (P.vertices.length - 1) <;> by_cases h2 : t' < 4 * (P.vertices.length - 1)
  · unfold walkPt at h
    simp only [zero_add] at h
    have hn : t / 4 < P.vertices.length - 1 := by omega
    have hn' : t' / 4 < P.vertices.length - 1 := by omega
    have m1 := segPt_meet (bond _ hn) (bond _ hn') (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) h
    have m2 := segPt_meet (bond _ hn') (bond _ hn) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) h.symm
    have e : t' / 4 = t / 4 := by
      rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
      · have := hv _ _ (by omega) (by omega) m1; omega
      · have := hv _ _ (by omega) (by omega) m1; omega
      · have a1 := hv _ _ (by omega) (by omega) m1
        have a2 := hv _ _ (by omega) (by omega) m2
        omega
      · have a1 := hv _ _ (by omega) (by omega) m1
        have a2 := hv _ _ (by omega) (by omega) m2
        omega
    rw [e] at h
    have := segPt_index_inj (bond _ hn) h
    omega
  · exfalso
    exact hend t h1 (by rw [h, show t' = 4 * (P.vertices.length - 1) by omega])
  · exfalso
    exact hend t' h2 (by rw [← h, show t = 4 * (P.vertices.length - 1) by omega])
  · omega

/-- **E1 (constructor).** The canonical micro-walk of a tile path `P`: the `4M + 1` points
`walkPt P.vertexAt 0 t`, `0 ≤ t ≤ 4M`, as a `MicroPath` (adjacency from `walkPt_unitStep`,
nodup from E2). -/
def microWalk (P : LatticePath 2) : MicroPath where
  vertices := (List.range (4 * (P.vertices.length - 1) + 1)).map
    (fun t => Point.toPosition (walkPt P.vertexAt 0 t))
  ne_nil := by simp
  chain := by
    rw [List.isChain_map, List.isChain_range_succ]
    intro m hm
    have hlen : 0 < P.vertices.length := List.length_pos_iff.mpr P.ne_nil
    apply adjacent_toPosition
    apply walkPt_unitStep
    simp only [zero_add]
    exact P.adjacent_vertexAt (by omega)
  nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    exact walkPt_injective P (by have := List.mem_range.mp hx; omega)
      (by have := List.mem_range.mp hy; omega) (toPosition_injective hxy)

theorem microWalk_len (P : LatticePath 2) :
    (microWalk P).vertices.length - 1 = 4 * (P.vertices.length - 1) := by
  simp [microWalk]

theorem microWalk_pt (P : LatticePath 2) {t : ℕ} (ht : t ≤ 4 * (P.vertices.length - 1)) :
    MicroPath.pt (microWalk P) t = walkPt P.vertexAt 0 t := by
  unfold MicroPath.pt
  rw [(microWalk P).vertexAt_eq (by simp [microWalk]; omega)]
  simp only [microWalk, List.getElem_map, List.getElem_range]
  exact ofPosition_toPosition _

theorem segPt_succ (A B : Position 2) (k : ℕ) :
    segPt A B (k + 1) = segPt A B k + (B 0 - A 0, B 1 - A 1) := by
  simp only [segPt, Prod.mk_add_mk]
  push_cast
  apply Prod.ext <;> simp <;> ring

/-- **E1.** The canonical micro-walk of a tile path with `M` bonds has `4M` steps, its points are
`walkPt P.vertexAt 0 t`, they decompose along bonds by `segPt` (`4n + k` is point `k` of the bond
`P_n → P_{n+1}`, `k ≤ 4`), and every micro-step `4n + k` (`k < 4`) has the heading of the tile
edge `P_n → P_{n+1}`. -/
theorem e1 (P : LatticePath 2) :
    (microWalk P).vertices.length - 1 = 4 * (P.vertices.length - 1) ∧
    (∀ t, t ≤ 4 * (P.vertices.length - 1) →
      MicroPath.pt (microWalk P) t = walkPt P.vertexAt 0 t) ∧
    (∀ n, n < P.vertices.length - 1 → ∀ k, k ≤ 4 →
      MicroPath.pt (microWalk P) (4 * n + k) = segPt (P.vertexAt n) (P.vertexAt (n + 1)) k) ∧
    (∀ n, n < P.vertices.length - 1 → ∀ k, k < 4 →
      ∀ (hm : Adjacent ((microWalk P).vertexAt (4 * n + k)) ((microWalk P).vertexAt (4 * n + k + 1)))
        (ht : Adjacent (P.vertexAt n) (P.vertexAt (n + 1))),
        incomingHeading hm = incomingHeading ht) := by
  have hlen : 0 < P.vertices.length := List.length_pos_iff.mpr P.ne_nil
  have dec : ∀ n, n < P.vertices.length - 1 → ∀ k, k ≤ 4 →
      MicroPath.pt (microWalk P) (4 * n + k) = segPt (P.vertexAt n) (P.vertexAt (n + 1)) k := by
    intro n hn k hk
    rw [microWalk_pt P (by omega)]
    by_cases hk4 : k < 4
    · unfold walkPt
      rw [show (4 * n + k) / 4 = n by omega, show (4 * n + k) % 4 = k by omega, zero_add]
    · have hk' : k = 4 := by omega
      subst hk'
      rw [walkPt_of_mod (by omega), show (4 * n + 4) / 4 = n + 1 by omega, zero_add,
        segPt_four]
  refine ⟨microWalk_len P, fun t ht => microWalk_pt P ht, dec, ?_⟩
  intro n hn k hk hm ht
  rw [incomingHeading_eq_iff]
  have h1 := dec n hn k (by omega)
  have h2 := dec n hn (k + 1) (by omega)
  have h2' : MicroPath.pt (microWalk P) (4 * n + k + 1) =
      segPt (P.vertexAt n) (P.vertexAt (n + 1)) (k + 1) := by
    rw [show 4 * n + k + 1 = 4 * n + (k + 1) by omega, h2]
  have hs := incomingHeading_spec ht
  have hB0 : P.vertexAt (n + 1) 0 = P.vertexAt n 0 + (incomingHeading ht).step 0 := by
    have := congrFun hs 0
    simp [Position.translate, add_comm] at this
    exact this
  have hB1 : P.vertexAt (n + 1) 1 = P.vertexAt n 1 + (incomingHeading ht).step 1 := by
    have := congrFun hs 1
    simp [Position.translate, add_comm] at this
    exact this
  apply Point.ofPosition_injective
  show MicroPath.pt (microWalk P) (4 * n + k + 1) = Point.ofPosition (Position.translate
    (incomingHeading ht).step ((microWalk P).vertexAt (4 * n + k)))
  rw [h2', segPt_succ]
  have e0 : (microWalk P).vertexAt (4 * n + k) 0 =
      (segPt (P.vertexAt n) (P.vertexAt (n + 1)) k).1 := congrArg Prod.fst h1
  have e1 : (microWalk P).vertexAt (4 * n + k) 1 =
      (segPt (P.vertexAt n) (P.vertexAt (n + 1)) k).2 := congrArg Prod.snd h1
  apply Prod.ext
  · simp only [Point.ofPosition_fst, Position.translate_apply, Prod.fst_add, e0]
    omega
  · simp only [Point.ofPosition_snd, Position.translate_apply, Prod.snd_add, e1]
    omega

/-- **E3 (incidence).** For adjacent tile positions `A, B`, the segment `(A, B)` contains the
microgrid point `x` iff `x = segPt A B k` for some `0 ≤ k ≤ 4`. -/
theorem segmentHits_iff {A B : Position 2} (h : Adjacent A B) (x : Point) :
    SegmentHits (A, B) x ↔ ∃ k : ℕ, k ≤ 4 ∧ x = segPt A B k := by
  obtain ⟨x1, x2⟩ := x
  unfold SegmentHits OnSegment scale4Position
  dsimp only
  rcases segPt_cases h with ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩
  · constructor
    · intro hx
      refine ⟨(x1 - 4 * A 0).toNat, by omega, ?_⟩
      rw [e]; simp only [Prod.mk.injEq]; omega
    · rintro ⟨k, hk, hx⟩
      rw [e] at hx; simp only [Prod.mk.injEq] at hx; omega
  · constructor
    · intro hx
      refine ⟨(4 * A 0 - x1).toNat, by omega, ?_⟩
      rw [e]; simp only [Prod.mk.injEq]; omega
    · rintro ⟨k, hk, hx⟩
      rw [e] at hx; simp only [Prod.mk.injEq] at hx; omega
  · constructor
    · intro hx
      refine ⟨(x2 - 4 * A 1).toNat, by omega, ?_⟩
      rw [e]; simp only [Prod.mk.injEq]; omega
    · rintro ⟨k, hk, hx⟩
      rw [e] at hx; simp only [Prod.mk.injEq] at hx; omega
  · constructor
    · intro hx
      refine ⟨(4 * A 1 - x2).toNat, by omega, ?_⟩
      rw [e]; simp only [Prod.mk.injEq]; omega
    · rintro ⟨k, hk, hx⟩
      rw [e] at hx; simp only [Prod.mk.injEq] at hx; omega

theorem stepVector_vertical (d : AxisSign) : stepVector ⟨1, d⟩ = (0, d.coefficient) := by
  apply Prod.ext <;>
    simp [stepVector, Point.ofPosition, Direction.step, Pi.single_apply]

/-- **E3 (ray clearance).** Let `Q` be a micro path all of whose points lie on obstacle segments,
and let `Q.pt j` be the midpoint of the bond `A B`, which is vertically visible in the direction
of sign `d` (the viewing direction `⟨1, d⟩`).  Then no point of `Q` in the column of `Q.pt j` lies
on the open ray: `d.coefficient * (y_i - y_j) ≤ 0` for all such `i`. -/
theorem e3_clearance (Q : MicroPath) {O : Set Segment} (d : AxisSign) {A B : Position 2}
    (hvis : VisibleFrom O ⟨1, d⟩ A B) (j : ℕ) (hm : Q.pt j = scale4Midpoint A B)
    (hcov : ∀ i ≤ Q.len, ∃ s ∈ O, SegmentHits s (Q.pt i)) :
    ∀ i ≤ Q.len, (Q.pt i).1 = (Q.pt j).1 → d.coefficient * ((Q.pt i).2 - (Q.pt j).2) ≤ 0 := by
  intro i hi hcol
  by_contra hpos
  have hpos : 0 < d.coefficient * ((Q.pt i).2 - (Q.pt j).2) := by omega
  obtain ⟨s, hs, hsh⟩ := hcov i hi
  apply hvis s hs (Q.pt i) _ hsh
  rw [← hm]
  refine ⟨d.coefficient * ((Q.pt i).2 - (Q.pt j).2), hpos, ?_, ?_⟩
  · rw [stepVector_vertical]; simp [hcol]
  · rw [stepVector_vertical]
    simp only
    rcases coeff_cases d with hc | hc <;> rw [hc] <;> ring

/-- **E3 (generic core corollary).** If the two end points of a micro core `Q` are the midpoints
of bonds `A B` and `C D` that are vertically visible in the directions of signs `d0`, `d1`, and
the core is covered by the obstacles `O`, then the two clearance fields of a `TwoEndedCut` hold. -/
theorem e3_cut_clearance (Q : MicroPath) {O : Set Segment} (d0 d1 : AxisSign)
    {A B C D : Position 2} (hv0 : VisibleFrom O ⟨1, d0⟩ A B) (hv1 : VisibleFrom O ⟨1, d1⟩ C D)
    (h0 : Q.pt 0 = scale4Midpoint A B) (h1 : Q.pt Q.len = scale4Midpoint C D)
    (hcov : ∀ i ≤ Q.len, ∃ s ∈ O, SegmentHits s (Q.pt i)) :
    (∀ i ≤ Q.len, (Q.pt i).1 = (Q.pt 0).1 →
      d0.coefficient * ((Q.pt i).2 - (Q.pt 0).2) ≤ 0) ∧
    (∀ i ≤ Q.len, (Q.pt i).1 = (Q.pt Q.len).1 →
      d1.coefficient * ((Q.pt i).2 - (Q.pt Q.len).2) ≤ 0) :=
  ⟨e3_clearance Q d0 hv0 0 h0 hcov, e3_clearance Q d1 hv1 Q.len h1 hcov⟩

/-- A point of a bond in the column `4c + 2` is the bond midpoint (index `2`). -/
theorem segPt_mid {A B : Position 2} (h : Adjacent A B) {k : ℕ} (hk : k < 4) {c y : ℤ}
    (e : segPt A B k = (4 * c + 2, y)) : k = 2 ∧ segPt A B k = scale4Midpoint A B := by
  rcases segPt_cases h with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ <;>
    rw [e'] at e <;> simp only [Prod.mk.injEq] at e
  · refine ⟨by omega, ?_⟩
    rw [e', show k = 2 by omega]; simp only [scale4Midpoint, Prod.mk.injEq]; push_cast; omega
  · refine ⟨by omega, ?_⟩
    rw [e', show k = 2 by omega]; simp only [scale4Midpoint, Prod.mk.injEq]; push_cast; omega
  · omega
  · omega

/-- **E4, transported to the E1 pieces.** Along `microWalk P` (`n < M`, `k < 4`, point
`pt (4n + k) = segPt P_n P_{n+1} k`): tile points occur only at `k = 0`, with `P_n` the tile; a
point in a non-tile column `4c + m` (`0 < m < 4`) lies on the horizontal bond `P_n P_{n+1}` of tile
column `c` and row `P_n 1`; at `m = 2` it is the bond midpoint and `k = 2`; and two micro-points of
`microWalk P` coincide only when they have the same index. -/
theorem e4_micro (P : LatticePath 2) :
    (∀ n, n < P.vertices.length - 1 → ∀ k, k < 4 → ∀ c r : ℤ,
      MicroPath.pt (microWalk P) (4 * n + k) = (4 * c, 4 * r) →
        k = 0 ∧ P.vertexAt n 0 = c ∧ P.vertexAt n 1 = r) ∧
    (∀ n, n < P.vertices.length - 1 → ∀ k, k < 4 → ∀ c m y : ℤ, 0 < m → m < 4 →
      MicroPath.pt (microWalk P) (4 * n + k) = (4 * c + m, y) →
        HorizontalAt (P.vertexAt n, P.vertexAt (n + 1)) c (P.vertexAt n 1) ∧
          y = 4 * P.vertexAt n 1) ∧
    (∀ n, n < P.vertices.length - 1 → ∀ k, k < 4 → ∀ c y : ℤ,
      MicroPath.pt (microWalk P) (4 * n + k) = (4 * c + 2, y) →
        k = 2 ∧ MicroPath.pt (microWalk P) (4 * n + k) =
          scale4Midpoint (P.vertexAt n) (P.vertexAt (n + 1))) ∧
    (∀ t t', t ≤ 4 * (P.vertices.length - 1) → t' ≤ 4 * (P.vertices.length - 1) →
      MicroPath.pt (microWalk P) t = MicroPath.pt (microWalk P) t' → t = t') := by
  have hlen : 0 < P.vertices.length := List.length_pos_iff.mpr P.ne_nil
  have dec := (e1 P).2.2.1
  have bond : ∀ n, n < P.vertices.length - 1 → Adjacent (P.vertexAt n) (P.vertexAt (n + 1)) :=
    fun n hn => P.adjacent_vertexAt (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn k hk c r e
    rw [dec n hn k (by omega)] at e
    exact segPt_tile (bond n hn) hk e
  · intro n hn k hk c m y hm0 hm4 e
    rw [dec n hn k (by omega)] at e
    exact segPt_offcol (bond n hn) hk hm0 hm4 e
  · intro n hn k hk c y e
    rw [dec n hn k (by omega)] at e ⊢
    exact segPt_mid (bond n hn) hk e
  · intro t t' ht ht' h
    rw [(e1 P).2.1 t ht, (e1 P).2.1 t' ht'] at h
    exact walkPt_injective P ht ht' h

end Planar

end Geometry

end Tile



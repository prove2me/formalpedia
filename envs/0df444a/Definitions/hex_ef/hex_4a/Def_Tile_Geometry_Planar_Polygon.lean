-- Prove2me | Definitions.hex_ef.hex_4a.Def_Tile_Geometry_Planar_Polygon
-- name    : Tile_Geometry_Planar_Polygon
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:18:24.595194+00:00
-- url     : https://prove2.me/theorems/ef4a2103-fded-410a-b9ff-a85f6112c62b
-- title:
--   Tile.Geometry.Planar.Polygon
-- statement:
--   The canonical pump polygon.
--
--   Definition layer of module `Tile.Geometry.Planar.Polygon` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Planar/Polygon.lean

import Definitions.hex_5f.hex_e8.Def_Tile_Geometry_Planar_Visibility

namespace Tile

namespace Geometry

namespace LatticePath

variable {d : ℕ} (P : LatticePath d)

/-- The `s`-th vertex (total; `0` past the end). -/
def vertexAt (s : ℕ) : Position d := P.vertices.getD s 0

theorem vertexAt_eq {s : ℕ} (hs : s < P.vertices.length) : P.vertexAt s = P.vertices[s] := by
  unfold vertexAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]

theorem adjacent_vertexAt {s : ℕ} (hs : s + 1 < P.vertices.length) :
    Adjacent (P.vertexAt s) (P.vertexAt (s + 1)) := by
  rw [P.vertexAt_eq (by omega), P.vertexAt_eq hs]
  exact P.chain.getElem s hs

theorem vertexAt_inj {s t : ℕ} (hs : s < P.vertices.length) (ht : t < P.vertices.length)
    (h : P.vertexAt s = P.vertexAt t) : s = t := by
  rw [P.vertexAt_eq hs, P.vertexAt_eq ht] at h
  exact (P.nodup.getElem_inj_iff).mp h

theorem bond_vertexAt {s : ℕ} (hs : s + 1 < P.vertices.length) :
    (P.vertexAt s, P.vertexAt (s + 1)) ∈ P.bonds :=
  P.mem_bonds_iff.mpr ⟨s, hs, by rw [P.vertexAt_eq (by omega), P.vertexAt_eq hs]⟩

end LatticePath

namespace Planar

/-- The `k`-th microgrid point of the bond `A → B` (`k = 0`: `4A`, `k = 4`: `4B`). -/
def segPt (A B : Position 2) (k : ℕ) : Point :=
  (4 * A 0 + (k : ℤ) * (B 0 - A 0), 4 * A 1 + (k : ℤ) * (B 1 - A 1))

theorem adjacent_coords {A B : Position 2} (h : Adjacent A B) :
    (B 0 = A 0 + 1 ∧ B 1 = A 1) ∨ (B 0 = A 0 - 1 ∧ B 1 = A 1) ∨
      (B 0 = A 0 ∧ B 1 = A 1 + 1) ∨ (B 0 = A 0 ∧ B 1 = A 1 - 1) := by
  have := unitStep_ofPosition_iff.mpr h
  simpa [UnitStep] using this

theorem segPt_cases {A B : Position 2} (h : Adjacent A B) :
    (B 0 = A 0 + 1 ∧ B 1 = A 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0 + k, 4 * A 1)) ∨
      (B 0 = A 0 - 1 ∧ B 1 = A 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0 - k, 4 * A 1)) ∨
      (B 0 = A 0 ∧ B 1 = A 1 + 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0, 4 * A 1 + k)) ∨
      (B 0 = A 0 ∧ B 1 = A 1 - 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0, 4 * A 1 - k)) := by
  rcases adjacent_coords h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h0, h1, fun k => by simp [segPt, h0, h1]⟩
  · exact Or.inr (Or.inl ⟨h0, h1, fun k => by simp [segPt, h0, h1]; ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, fun k => by simp [segPt, h0, h1]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, fun k => by simp [segPt, h0, h1]; ring⟩))

theorem segPt_zero (A B : Position 2) : segPt A B 0 = scale4Position A := by
  simp [segPt, scale4Position]

theorem segPt_four (A B : Position 2) : segPt A B 4 = scale4Position B := by
  simp only [segPt, scale4Position, Nat.cast_ofNat, Prod.mk.injEq]
  constructor <;> ring

theorem segPt_unitStep {A B : Position 2} (h : Adjacent A B) (k : ℕ) :
    UnitStep (segPt A B k) (segPt A B (k + 1)) := by
  rcases segPt_cases h with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
    rw [e, e] <;> dsimp only [UnitStep] <;> push_cast <;> omega

/-- A microgrid point of a bond in a non-tile column `4c + m` (`0 < m < 4`): the bond is
horizontal in tile column `c`, and the point is on its row. -/
theorem segPt_offcol {A B : Position 2} (h : Adjacent A B) {k : ℕ} (hk : k < 4) {c m y : ℤ}
    (hm0 : 0 < m) (hm4 : m < 4) (e : segPt A B k = (4 * c + m, y)) :
    HorizontalAt (A, B) c (A 1) ∧ y = 4 * A 1 := by
  rcases segPt_cases h with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ <;>
    rw [e'] at e <;> simp only [Prod.mk.injEq] at e <;> refine ⟨?_, by omega⟩ <;>
    dsimp only [HorizontalAt] <;> omega

/-- A microgrid tile point `(4c, 4r)` on a bond `A → B` at an index `k < 4` is `4A`. -/
theorem segPt_tile {A B : Position 2} (h : Adjacent A B) {k : ℕ} (hk : k < 4) {c r : ℤ}
    (e : segPt A B k = (4 * c, 4 * r)) : k = 0 ∧ A 0 = c ∧ A 1 = r := by
  rcases segPt_cases h with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ <;>
    rw [e'] at e <;> simp only [Prod.mk.injEq] at e <;> omega

/-- **Two bonds meet only at a shared endpoint or along the same bond**: a common microgrid
point at indices `k, l < 4` forces the start `A` of the first bond to be an endpoint of the
second. -/
theorem segPt_meet {A B C D : Position 2} (hAB : Adjacent A B) (hCD : Adjacent C D)
    {k l : ℕ} (hk : k < 4) (hl : l < 4) (e : segPt A B k = segPt C D l) : A = C ∨ A = D := by
  have key : (A 0 = C 0 ∧ A 1 = C 1) ∨ (A 0 = D 0 ∧ A 1 = D 1) := by
    rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
      rcases segPt_cases hCD with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
      rw [ea, ec] at e <;> simp only [Prod.mk.injEq] at e <;> omega
  rcases key with ⟨x0, x1⟩ | ⟨x0, x1⟩
  · exact Or.inl (position2_ext x0 x1)
  · exact Or.inr (position2_ext x0 x1)

/-- Points of one bond are distinct. -/
theorem segPt_index_inj {A B : Position 2} (h : Adjacent A B) {k l : ℕ}
    (e : segPt A B k = segPt A B l) : k = l := by
  rcases segPt_cases h with ⟨-, -, ea⟩ | ⟨-, -, ea⟩ | ⟨-, -, ea⟩ | ⟨-, -, ea⟩ <;>
    rw [ea, ea] at e <;> simp only [Prod.mk.injEq] at e <;> omega

/-- The `n`-th microgrid point along the sequence `p`, started at index `b`: point
`n mod 4` of the bond `p (b + n/4) → p (b + n/4 + 1)`. -/
def walkPt (p : ℕ → Position 2) (b n : ℕ) : Point :=
  segPt (p (b + n / 4)) (p (b + n / 4 + 1)) (n % 4)

theorem walkPt_unitStep {p : ℕ → Position 2} {b n : ℕ}
    (h : Adjacent (p (b + n / 4)) (p (b + n / 4 + 1))) :
    UnitStep (walkPt p b n) (walkPt p b (n + 1)) := by
  unfold walkPt
  by_cases hn : n % 4 < 3
  · rw [show (n + 1) / 4 = n / 4 by omega, show (n + 1) % 4 = n % 4 + 1 by omega]
    exact segPt_unitStep h _
  · rw [show (n + 1) / 4 = n / 4 + 1 by omega, show (n + 1) % 4 = 0 by omega,
      show n % 4 = 3 by omega, segPt_zero, show b + (n / 4 + 1) = b + n / 4 + 1 by omega,
      ← segPt_four (p (b + n / 4)) (p (b + n / 4 + 1))]
    exact segPt_unitStep h 3

theorem walkPt_of_mod {p : ℕ → Position 2} {b n : ℕ} (hn : n % 4 = 0) :
    walkPt p b n = scale4Position (p (b + n / 4)) := by
  rw [walkPt, hn, segPt_zero]

namespace PumpPolygonData

end PumpPolygonData

namespace ClosedWalk

end ClosedWalk

namespace PumpPolygonDataWest

end PumpPolygonDataWest

namespace PolygonExample

end PolygonExample

end Planar

end Geometry

end Tile



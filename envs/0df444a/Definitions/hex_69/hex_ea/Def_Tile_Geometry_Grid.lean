-- Prove2me | Definitions.hex_69.hex_ea.Def_Tile_Geometry_Grid
-- name    : Tile_Geometry_Grid
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:10:52.065198+00:00
-- url     : https://prove2.me/theorems/69ea6217-0526-4b8d-b0c9-de7cd2023865
-- title:
--   Tile.Geometry.Grid
-- statement:
--   Grid adjacency.
--
--   Definition layer of module `Tile.Geometry.Grid` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Grid.lean

import Definitions.hex_5a.hex_bb.Def_Tile_Geometry_Direction

namespace Tile

namespace Geometry

/-- Two lattice positions are grid-adjacent when one is obtained from the other
by a signed unit coordinate step. -/
def Adjacent {d : ℕ} (p q : Position d) : Prop :=
  ∃ e : Direction d, q = Position.translate e.step p

namespace Adjacent

theorem of_step {d : ℕ} (p : Position d) (e : Direction d) :
    Adjacent p (Position.translate e.step p) := ⟨e, rfl⟩

theorem not_self {d : ℕ} (p : Position d) : ¬Adjacent p p := by
  rintro ⟨e, h⟩
  apply Direction.step_ne_zero e
  have hsub := congrArg (fun q : Position d => q - p) h
  simpa [Position.translate] using hsub.symm

theorem ne {d : ℕ} {p q : Position d} (h : Adjacent p q) : p ≠ q := by
  intro hpq
  subst q
  exact not_self p h

/-- Grid adjacency is symmetric because every signed axis has an opposite. -/
theorem symm {d : ℕ} {p q : Position d} (h : Adjacent p q) : Adjacent q p := by
  rcases h with ⟨e, rfl⟩
  refine ⟨e.opposite, ?_⟩
  symm
  rw [Direction.step_opposite]
  exact Position.translate_neg e.step p

/-- Translating both endpoints preserves a grid edge. -/
theorem translate {d : ℕ} (v : Position d) {p q : Position d}
    (h : Adjacent p q) :
    Adjacent (Position.translate v p) (Position.translate v q) := by
  rcases h with ⟨e, rfl⟩
  refine ⟨e, ?_⟩
  ext i
  simp only [Position.translate_apply, Direction.step]
  exact add_left_comm (v i) (e.step i) (p i)

/-- An oriented grid edge has a unique signed direction. -/
theorem direction_unique {d : ℕ} {p q : Position d} {e f : Direction d}
    (he : q = Position.translate e.step p)
    (hf : q = Position.translate f.step p) : e = f := by
  apply Direction.step_injective
  ext i
  exact add_right_cancel (congrFun (he.symm.trans hf) i)

end Adjacent

end Geometry

end Tile



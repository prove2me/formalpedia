-- Prove2me | Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma
-- name    : LangtonsAnt_HighwayLemma
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:23.167276+00:00
-- url     : https://prove2.me/theorems/65d30c46-9d57-576c-ac01-acd51bb1383b
-- title:
--   Langton's ant — HighwayLemma definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/HighwayLemma.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Spatial translation covariance, locality (`Agree`) on arbitrary regions, shifted forward-invariant regions, and the Highway Lemma.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_HighwayLemma`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/HighwayLemma.lean

import Definitions.hex_77.hex_a7.Def_LangtonsAnt_Basic

/-
The Highway Lemma: if, inside a region `R` with `R + v ⊆ R`, the world after
one period is the old world shifted by `v`, and the ant did not leave `R`
during that period, then the ant's motion is periodic with drift `v` forever.
-/

namespace LangtonsAnt

/-! ### Cell arithmetic -/

theorem Cell.add_sub_cancel (a v : Cell) : a + v - v = a := by
  apply Cell.ext <;> simp <;> omega

theorem Cell.sub_add_cancel (a v : Cell) : a - v + v = a := by
  apply Cell.ext <;> simp <;> omega

theorem Cell.add_right_comm (a b c : Cell) : a + b + c = a + c + b := by
  apply Cell.ext <;> simp <;> omega

theorem Cell.eq_add_iff_sub_eq (z p v : Cell) : z = p + v ↔ z - v = p := by
  constructor
  · intro h; rw [h, Cell.add_sub_cancel]
  · intro h; rw [← h, Cell.sub_add_cancel]

/-! ### Translation covariance -/

/-- The state `s` translated by `v`. -/
def shift (v : Cell) (s : State) : State where
  col := fun z => s.col (z - v)
  pos := s.pos + v
  dir := s.dir

/-! ### Locality -/

/-- Two states agree on a region `R`: same position, same heading, same colors on `R`. -/
structure Agree (R : Cell → Prop) (s t : State) : Prop where
  pos : s.pos = t.pos
  dir : s.dir = t.dir
  col : ∀ z, R z → s.col z = t.col z

theorem Agree.mono {R R' : Cell → Prop} {s t : State} (h : Agree R s t)
    (hR : ∀ z, R' z → R z) : Agree R' s t :=
  ⟨h.pos, h.dir, fun z hz => h.col z (hR z hz)⟩

/-! ### The induction -/

/-- The region `R` translated by `k • v`. -/
def shiftRegion (R : Cell → Prop) (v : Cell) : Nat → Cell → Prop
  | 0 => R
  | k + 1 => fun z => shiftRegion R v k (z - v)

end LangtonsAnt



-- Prove2me | Definitions.hex_d8.hex_8c.Def_Tile_Geometry_Planar_Turn
-- name    : Tile_Geometry_Planar_Turn
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:11:51.35352+00:00
-- url     : https://prove2.me/theorems/d88c4cfc-3929-4193-a944-699e4de2ddd9
-- title:
--   Tile.Geometry.Planar.Turn
-- statement:
--   Planar turns: incoming heading, signed outgoing order, sign transport.
--
--   Definition layer of module `Tile.Geometry.Planar.Turn` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Planar/Turn.lean

import Definitions.hex_69.hex_ea.Def_Tile_Geometry_Grid
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace Tile

namespace Geometry

namespace Planar

/-- `+x`. -/
def east : Direction 2 := ⟨0, .positive⟩

/-- `-x`. -/
def west : Direction 2 := ⟨0, .negative⟩

/-- `+y`. -/
def north : Direction 2 := ⟨1, .positive⟩

/-- `-y`. -/
def south : Direction 2 := ⟨1, .negative⟩

theorem direction_cases (e : Direction 2) : e = east ∨ e = west ∨ e = north ∨ e = south := by
  obtain ⟨a, s⟩ := e
  fin_cases a <;> cases s <;> simp [east, west, north, south]

/-- The counterclockwise quarter turn: `east ↦ north ↦ west ↦ south ↦ east`. -/
def turnLeft (e : Direction 2) : Direction 2 :=
  if e.axis = 0 then ⟨1, e.sign⟩ else ⟨0, e.sign.opposite⟩

/-- The clockwise quarter turn: `east ↦ south ↦ west ↦ north ↦ east`. -/
def turnRight (e : Direction 2) : Direction 2 :=
  if e.axis = 0 then ⟨1, e.sign.opposite⟩ else ⟨0, e.sign⟩

/-- The four outgoing directions at a vertex entered with heading `h`: left, straight,
right and back are pairwise distinct and exhaust `Direction 2`. -/
theorem turn_cases (h e : Direction 2) :
    e = turnLeft h ∨ e = h ∨ e = turnRight h ∨ e = h.opposite := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;>
    rcases direction_cases e with rfl | rfl | rfl | rfl <;> decide

theorem turnLeft_ne_self (h : Direction 2) : turnLeft h ≠ h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnRight_ne_self (h : Direction 2) : turnRight h ≠ h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnLeft_ne_turnRight (h : Direction 2) : turnLeft h ≠ turnRight h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnLeft_ne_opposite (h : Direction 2) : turnLeft h ≠ h.opposite := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnRight_ne_opposite (h : Direction 2) : turnRight h ≠ h.opposite := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

/-- The nonbacktracking alternatives after heading `h` are exactly left, straight, right. -/
theorem nonbacktracking_iff (h e : Direction 2) :
    e ≠ h.opposite ↔ e = turnLeft h ∨ e = h ∨ e = turnRight h := by
  constructor
  · intro he
    rcases turn_cases h e with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exact absurd h1 he
  · rintro (he | he | he) <;> rw [he]
    · exact turnLeft_ne_opposite h
    · exact (Direction.opposite_ne_self h).symm
    · exact turnRight_ne_opposite h

/-- Rank of the outgoing direction `e` after heading `h`, for the sign `ε`: for
`ε = positive` (right priority) left `0`, straight `1`, right `2`; for `ε = negative`
(left priority) right `0`, straight `1`, left `2`; backtracking `3` in both cases. -/
def signedRank : AxisSign → Direction 2 → Direction 2 → ℕ
  | .positive, h, e =>
      if e = turnLeft h then 0 else if e = h then 1 else if e = turnRight h then 2 else 3
  | .negative, h, e =>
      if e = turnRight h then 0 else if e = h then 1 else if e = turnLeft h then 2 else 3

/-- **Signed outgoing order** (plan §7.10 `signedOutgoingOrder`).  For the heading `h` of
the incoming edge, `signedOutgoingOrder ε h a b` holds when `a` and `b` are nonbacktracking
outgoing directions and `b` is strictly more `ε`-priority than `a` (for `ε = positive`:
`b` lies clockwise after `a`, i.e. turns further right, MW17 Def. 2.6/2.7). -/
def signedOutgoingOrder (ε : AxisSign) (h a b : Direction 2) : Prop :=
  a ≠ h.opposite ∧ b ≠ h.opposite ∧ signedRank ε h a < signedRank ε h b

instance (ε : AxisSign) (h a b : Direction 2) : Decidable (signedOutgoingOrder ε h a b) := by
  unfold signedOutgoingOrder; infer_instance

/-- The rank of each alternative, as a closed formula: `signedRank ε h e` is the
position of `e` in the `ε`-order (left/straight/right for `positive`, mirrored for
`negative`). -/
theorem signedRank_turnLeft (h : Direction 2) :
    signedRank .positive h (turnLeft h) = 0 ∧ signedRank .negative h (turnLeft h) = 2 := by
  simp [signedRank, turnLeft_ne_turnRight, (turnLeft_ne_self h)]

theorem signedRank_self (h : Direction 2) :
    signedRank .positive h h = 1 ∧ signedRank .negative h h = 1 := by
  simp [signedRank, (turnLeft_ne_self h).symm, (turnRight_ne_self h).symm]

theorem signedRank_turnRight (h : Direction 2) :
    signedRank .positive h (turnRight h) = 2 ∧ signedRank .negative h (turnRight h) = 0 := by
  simp [signedRank, (turnLeft_ne_turnRight h).symm, turnRight_ne_self]

/-- Every nonbacktracking alternative has rank below three, and changing the sign maps
rank `r` to `2 - r`. -/
theorem signedRank_spec (ε : AxisSign) {h e : Direction 2} (he : e ≠ h.opposite) :
    signedRank ε h e < 3 ∧ signedRank ε.opposite h e = 2 - signedRank ε h e := by
  obtain ⟨l1, l2⟩ := signedRank_turnLeft h
  obtain ⟨s1, s2⟩ := signedRank_self h
  obtain ⟨r1, r2⟩ := signedRank_turnRight h
  rcases (nonbacktracking_iff h e).mp he with he' | he' | he' <;> rw [he'] <;> cases ε <;>
    refine ⟨?_, ?_⟩ <;> simp [AxisSign.opposite, l1, l2, s1, s2, r1, r2]

/-- The rank separates the three nonbacktracking alternatives. -/
theorem signedRank_inj (ε : AxisSign) {h a b : Direction 2} (ha : a ≠ h.opposite)
    (hb : b ≠ h.opposite) (hab : signedRank ε h a = signedRank ε h b) : a = b := by
  have key : ∀ e, e ≠ h.opposite → signedRank .positive h e = 0 ∧ e = turnLeft h ∨
      signedRank .positive h e = 1 ∧ e = h ∨ signedRank .positive h e = 2 ∧ e = turnRight h := by
    intro e he
    rcases (nonbacktracking_iff h e).mp he with he' | he' | he' <;> rw [he']
    · exact Or.inl ⟨(signedRank_turnLeft h).1, rfl⟩
    · exact Or.inr (Or.inl ⟨(signedRank_self h).1, rfl⟩)
    · exact Or.inr (Or.inr ⟨(signedRank_turnRight h).1, rfl⟩)
  have hpos : signedRank .positive h a = signedRank .positive h b := by
    cases ε
    · have h1 := (signedRank_spec .negative ha).2
      have h2 := (signedRank_spec .negative hb).2
      have h3 := (signedRank_spec .negative ha).1
      have h4 := (signedRank_spec .negative hb).1
      simp only [AxisSign.opposite] at h1 h2
      omega
    · exact hab
  rcases key a ha with ⟨ra, rfl⟩ | ⟨ra, rfl⟩ | ⟨ra, rfl⟩ <;>
    rcases key b hb with ⟨rb, hb'⟩ | ⟨rb, hb'⟩ | ⟨rb, hb'⟩ <;>
    first | exact hb'.symm | omega

theorem signedOutgoingOrder_irrefl (ε : AxisSign) (h a : Direction 2) :
    ¬signedOutgoingOrder ε h a a := fun hh => lt_irrefl _ hh.2.2

theorem signedOutgoingOrder_trans {ε : AxisSign} {h a b c : Direction 2}
    (hab : signedOutgoingOrder ε h a b) (hbc : signedOutgoingOrder ε h b c) :
    signedOutgoingOrder ε h a c :=
  ⟨hab.1, hbc.2.1, lt_trans hab.2.2 hbc.2.2⟩

theorem signedOutgoingOrder_trichotomous (ε : AxisSign) {h a b : Direction 2}
    (ha : a ≠ h.opposite) (hb : b ≠ h.opposite) (hab : a ≠ b) :
    signedOutgoingOrder ε h a b ∨ signedOutgoingOrder ε h b a := by
  rcases lt_trichotomy (signedRank ε h a) (signedRank ε h b) with hlt | heq | hgt
  · exact Or.inl ⟨ha, hb, hlt⟩
  · exact absurd (signedRank_inj ε ha hb heq) hab
  · exact Or.inr ⟨hb, ha, hgt⟩

/-- **Incoming heading** (plan §7.10 `incomingHeading`): the direction of the explicit
grid edge `u → x`, i.e. the unique `h` with `x = u + h.step`. -/
noncomputable def incomingHeading {d : ℕ} {u x : Position d} (hux : Adjacent u x) :
    Direction d :=
  Classical.choose hux

theorem incomingHeading_spec {d : ℕ} {u x : Position d} (hux : Adjacent u x) :
    x = Position.translate (incomingHeading hux).step u :=
  Classical.choose_spec hux

theorem incomingHeading_eq_iff {d : ℕ} {u x : Position d} (hux : Adjacent u x)
    (e : Direction d) : incomingHeading hux = e ↔ x = Position.translate e.step u := by
  constructor
  · rintro rfl; exact incomingHeading_spec hux
  · intro he; exact Adjacent.direction_unique (incomingHeading_spec hux) he

/-- Stepping back along the heading's opposite returns to the predecessor. -/
theorem translate_opposite_incomingHeading {d : ℕ} {u x : Position d} (hux : Adjacent u x) :
    Position.translate (incomingHeading hux).opposite.step x = u := by
  have hs := incomingHeading_spec hux
  generalize incomingHeading hux = e at hs ⊢
  subst hs
  rw [Direction.step_opposite, Position.translate_neg]

/-- **Nonbacktracking = not back to the predecessor.**  After the explicit edge `u → x`,
the step from `x` in direction `e` avoids `u` exactly when `e` is not the opposite of the
incoming heading. -/
theorem translate_ne_predecessor_iff {d : ℕ} {u x : Position d} (hux : Adjacent u x)
    (e : Direction d) :
    Position.translate e.step x ≠ u ↔ e ≠ (incomingHeading hux).opposite := by
  rw [not_iff_not]
  constructor
  · intro he
    apply Direction.step_injective
    have h2 := translate_opposite_incomingHeading hux
    exact add_right_cancel (he.trans h2.symm)
  · rintro rfl; exact translate_opposite_incomingHeading hux

/-- The signed order read on an explicit incoming edge `u → x` and two outgoing edges
`x → y`, `x → z`: `z` is strictly more `ε`-priority than `y`. -/
def outgoingTurnOrder (ε : AxisSign) {u x y z : Position 2} (hux : Adjacent u x)
    (hxy : Adjacent x y) (hxz : Adjacent x z) : Prop :=
  signedOutgoingOrder ε (incomingHeading hux) (incomingHeading hxy) (incomingHeading hxz)

end Planar

end Geometry

end Tile



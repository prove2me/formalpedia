-- Prove2me | Definitions.hex_0d.hex_7a.Def_Tile_Witness_T18_Envelope
-- name    : Tile_Witness_T18_Envelope
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:21:29.232378+00:00
-- url     : https://prove2.me/theorems/0d7abb8c-9982-4620-be50-d006675cf872
-- title:
--   Tile.Witness.T18.Envelope
-- statement:
--   Figure-4 target envelopes.
--
--   Definition layer of module `Tile.Witness.T18.Envelope` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Witness/T18/Envelope.lean

import Definitions.hex_16.hex_9f.Def_Tile_Witness_T18_Production
import Definitions.hex_21.hex_25.Def_Tile_Blocks_Clean
import Mathlib.Tactic.FinCases

namespace Tile

namespace Witness

namespace T18

/-- A branch has completed its vertical stem and chosen the arm frontier at
column `repeats + 1`.  The finger may be absent or partially/completely grown. -/
def Branch.HasBackbone : Branch → ℕ → Prop
  | .open actual, expected
  | .turn actual, expected
  | .mid actual, expected
  | .tip actual, expected => actual = expected
  | _, _ => False

/-- Target normal forms possible immediately before the critical simulator
event: both arm backbones have the same chosen length, and the flagpole has
not yet appeared.  A decoded keystone is allowed. -/
def Shape.PreFlagpole (shape : Shape) (repeats : ℕ) : Prop :=
  shape.top.HasBackbone repeats ∧
    shape.bottom.HasBackbone repeats ∧
      (shape.tail = .absent ∨ shape.tail = .key repeats)

/-- A target prefix whose two independently chosen arm backbones have fixed
lengths and whose cooperative tail has not started.  The fingers may be at
any of their four finite control stages. -/
def Shape.NoTailBackbones (shape : Shape) (top bottom : ℕ) : Prop :=
  shape.top.HasBackbone top ∧
    shape.bottom.HasBackbone bottom ∧
      shape.tail = .absent

/-- The exact coordinate envelope of every no-tail prefix with the indicated
upper and lower arm lengths.  It consists of the seven-cell launcher column,
the two finite horizontal lanes, and the two three-cell finger columns. -/
def unequalArmEnvelope (top bottom : ℕ)
    (p : Geometry.Position 2) : Prop :=
  (p 0 = 0 ∧ -3 ≤ p 1 ∧ p 1 ≤ 3) ∨
    (1 ≤ p 0 ∧ p 0 ≤ (top : ℤ) ∧ p 1 = 3) ∨
      (1 ≤ p 0 ∧ p 0 ≤ (bottom : ℤ) ∧ p 1 = -3) ∨
        (p 0 = (top : ℤ) + 1 ∧ 1 ≤ p 1 ∧ p 1 ≤ 3) ∨
          (p 0 = (bottom : ℤ) + 1 ∧ -3 ≤ p 1 ∧ p 1 ≤ -1)

/-- The target coordinate one row above the prospective keystone of the
short lower arm. -/
def missingUpper (short : ℕ) : Geometry.Position 2 :=
  point ((short : ℤ) + 1) 1

/-- The target coordinate one row below the prospective keystone of the long
upper arm. -/
def missingLower (long : ℕ) : Geometry.Position 2 :=
  point ((long : ℤ) + 1) (-1)

/-- Both north-port columns of the shortened prospective keystone box. -/
def upperExitFamily (short : ℕ) (p : Geometry.Position 2) : Prop :=
  p = point (short : ℤ) 1 ∨ p = missingUpper short

/-- Both south-port columns of the original prospective keystone box. -/
def lowerExitFamily (long : ℕ) (p : Geometry.Position 2) : Prop :=
  p = point (long : ℤ) (-1) ∨ p = missingLower long

/-- The two possible normalized locations of a first physical placement in
the flagpole macroblock after unequal-arm pumping. -/
def tailExitFamily (top bottom : ℕ) (p : Geometry.Position 2) : Prop :=
  p = point ((top : ℤ) + 2) 0 ∨
    p = point ((bottom : ℤ) + 2) 0

/-- A finite-coordinate superset of every pre-flagpole target support.  It
contains the two arm lanes, the seed column, and the entire possible finger /
keystone column. -/
def criticalEnvelope (repeats : ℕ) (p : Geometry.Position 2) : Prop :=
  p = point 0 0 ∨
    (p 0 = 0 ∧ -3 ≤ p 1 ∧ p 1 ≤ 3) ∨
    (1 ≤ p 0 ∧ p 0 ≤ (repeats : ℤ) ∧ (p 1 = 3 ∨ p 1 = -3)) ∨
    (p 0 = (repeats : ℤ) + 1 ∧ -3 ≤ p 1 ∧ p 1 ≤ 3)

/-- Coordinate envelope for the completed equal-arm target.  It extends the
pre-flagpole envelope by exactly the flagpole and terminal flag cells.  This
is deliberately a coarse support bound: later local arguments intersect it
with a one-face neighborhood instead of inspecting Figure 4. -/
def flaggedEnvelope (repeats : ℕ) (p : Geometry.Position 2) : Prop :=
  criticalEnvelope repeats p ∨
    p = point ((repeats : ℤ) + 2) 0 ∨
      p = point ((repeats : ℤ) + 3) 0

theorem topArmValue_mem_criticalEnvelope (repeats : ℕ)
    {p : Geometry.Position 2} {role : Role}
    (hvalue : topArmValue repeats p = some role) :
    criticalEnvelope repeats p := by
  unfold topArmValue at hvalue
  split_ifs at hvalue with hone htwo hthree hrepeat
  · subst p
    simp [criticalEnvelope]
  · subst p
    simp [criticalEnvelope]
  · subst p
    simp [criticalEnvelope]
  · right
    right
    left
    exact ⟨hrepeat.2.1, hrepeat.2.2, Or.inl hrepeat.1⟩

theorem bottomArmValue_mem_criticalEnvelope (repeats : ℕ)
    {p : Geometry.Position 2} {role : Role}
    (hvalue : bottomArmValue repeats p = some role) :
    criticalEnvelope repeats p := by
  unfold bottomArmValue at hvalue
  split_ifs at hvalue with hone htwo hthree hrepeat
  · subst p
    simp [criticalEnvelope]
  · subst p
    simp [criticalEnvelope]
  · subst p
    simp [criticalEnvelope]
  · right
    right
    left
    exact ⟨hrepeat.2.1, hrepeat.2.2, Or.inr hrepeat.1⟩

theorem topValue_mem_criticalEnvelope {branch : Branch} {repeats : ℕ}
    {p : Geometry.Position 2} {role : Role}
    (hbackbone : branch.HasBackbone repeats)
    (hvalue : topValue branch p = some role) :
    criticalEnvelope repeats p := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      exact topArmValue_mem_criticalEnvelope repeats hvalue
  | turn actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with hfinger
      · subst p
        simp [criticalEnvelope]
      · exact topArmValue_mem_criticalEnvelope repeats hvalue
  | mid actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with hmid hturn
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · exact topArmValue_mem_criticalEnvelope repeats hvalue
  | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with htip hmid hturn
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · exact topArmValue_mem_criticalEnvelope repeats hvalue

theorem bottomValue_mem_criticalEnvelope {branch : Branch}
    {repeats : ℕ} {p : Geometry.Position 2} {role : Role}
    (hbackbone : branch.HasBackbone repeats)
    (hvalue : bottomValue branch p = some role) :
    criticalEnvelope repeats p := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      exact bottomArmValue_mem_criticalEnvelope repeats hvalue
  | turn actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with hfinger
      · subst p
        simp [criticalEnvelope]
      · exact bottomArmValue_mem_criticalEnvelope repeats hvalue
  | mid actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with hmid hturn
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · exact bottomArmValue_mem_criticalEnvelope repeats hvalue
  | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with htip hmid hturn
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · exact bottomArmValue_mem_criticalEnvelope repeats hvalue

/-- Every occupied target cell before the flagpole lies in the explicit
coordinate envelope. -/
theorem Shape.PreFlagpole.support_subset_criticalEnvelope {shape : Shape}
    {repeats : ℕ} (hshape : shape.PreFlagpole repeats)
    {p : Geometry.Position 2} (hoccupied : p ∈ (shapeAssembly shape).support) :
    criticalEnvelope repeats p := by
  change (roleAt shape p).map tile ≠ none at hoccupied
  cases hrole : roleAt shape p with
  | none => simp [hrole] at hoccupied
  | some role =>
      by_cases horigin : p = Geometry.Position.origin
      · left
        rw [horigin]
        apply funext
        exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      · simp only [roleAt, horigin, ↓reduceIte] at hrole
        cases htop : topValue shape.top p with
        | some topRole =>
            have hsame : topRole = role := by simpa [htop] using hrole
            subst topRole
            exact topValue_mem_criticalEnvelope hshape.1 htop
        | none =>
            simp only [htop] at hrole
            cases hbottom : bottomValue shape.bottom p with
            | some bottomRole =>
                have hsame : bottomRole = role := by simpa [hbottom] using hrole
                subst bottomRole
                exact bottomValue_mem_criticalEnvelope hshape.2.1 hbottom
            | none =>
                simp only [hbottom] at hrole
                rcases hshape.2.2 with htail | htail
                · rw [htail] at hrole
                  simp [tailValue] at hrole
                · rw [htail] at hrole
                  simp only [tailValue] at hrole
                  split_ifs at hrole with hkey
                  · subst p
                    simp [criticalEnvelope]

/-- Exact four-neighbor expansion of `WithinOneFace` in the two-dimensional
coordinate notation.  This is the finite logical replacement for inspecting
the four squares touching a drawn square. -/
theorem withinOneFace_point_cases {x y : ℤ} {q : Geometry.Position 2}
    (hnear : Blocks.WithinOneFace (point x y) q) :
    q = point x y ∨ q = point (x + 1) y ∨ q = point (x - 1) y ∨
      q = point x (y + 1) ∨ q = point x (y - 1) := by
  rcases hnear with rfl | ⟨direction, rfl⟩
  · exact Or.inl rfl
  · rcases direction with ⟨axis, sign⟩
    fin_cases axis <;> cases sign
    · right
      right
      left
      ext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.Direction.step,
          Geometry.AxisSign.coefficient] <;> omega
    · right
      left
      ext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.Direction.step,
          Geometry.AxisSign.coefficient] <;> omega
    · right
      right
      right
      right
      ext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.Direction.step,
          Geometry.AxisSign.coefficient] <;> omega
    · right
      right
      right
      left
      ext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.Direction.step,
          Geometry.AxisSign.coefficient] <;> omega

/-- No target support lies within one full-grid face of the interior central
moat.  The one-column margins are explicit: the seed stem is west of `x = 2`,
and the possible finger/keystone column is east of `x = repeats - 1`. -/
theorem Shape.PreFlagpole.no_target_neighbor_interiorMoat
    {shape : Shape} {repeats : ℕ} (hshape : shape.PreFlagpole repeats)
    {x y : ℤ} (hwest : 2 ≤ x) (heast : x ≤ (repeats : ℤ) - 1)
    (hbottom : -1 ≤ y) (htop : y ≤ 1) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace (point x y) q := by
  intro q hq hnear
  have henvelope := hshape.support_subset_criticalEnvelope hq
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [criticalEnvelope, point_zero, point_one] at henvelope <;>
    rcases henvelope with hseed | hstem | harm | hfinger
  all_goals
    first
    | have := point_eq_point.mp hseed
      omega
    | rcases hstem with ⟨_, _, _⟩
      omega
    | rcases harm with ⟨_, _, hy | hy⟩
      all_goals omega
    | rcases hfinger with ⟨_, _, _⟩
      omega

/-- Two columns east of the possible finger/keystone column, clean fuzz can no
longer be justified by any represented target cell. -/
theorem Shape.PreFlagpole.no_target_neighbor_farEast
    {shape : Shape} {repeats : ℕ} (hshape : shape.PreFlagpole repeats)
    {x y : ℤ} (heast : (repeats : ℤ) + 3 ≤ x) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace (point x y) q := by
  intro q hq hnear
  have henvelope := hshape.support_subset_criticalEnvelope hq
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [criticalEnvelope, point_zero, point_one] at henvelope <;>
    rcases henvelope with hseed | hstem | harm | hfinger
  all_goals
    first
    | have := point_eq_point.mp hseed
      omega
    | rcases hstem with ⟨_, _, _⟩
      omega
    | rcases harm with ⟨_, _, _⟩
      omega
    | rcases hfinger with ⟨_, _, _⟩
      omega

/-- Rows two cells below the lower arm lane are outside the full one-face
clean neighborhood. -/
theorem Shape.PreFlagpole.no_target_neighbor_farSouth
    {shape : Shape} {repeats : ℕ} (hshape : shape.PreFlagpole repeats)
    {x y : ℤ} (hsouth : y ≤ -5) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace (point x y) q := by
  intro q hq hnear
  have henvelope := hshape.support_subset_criticalEnvelope hq
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [criticalEnvelope, point_zero, point_one] at henvelope <;>
    rcases henvelope with hseed | hstem | harm | hfinger
  all_goals
    first
    | have := point_eq_point.mp hseed
      omega
    | rcases hstem with ⟨_, _, _⟩
      omega
    | rcases harm with ⟨_, _, hy | hy⟩
      all_goals omega
    | rcases hfinger with ⟨_, _, _⟩
      omega

end T18

end Witness

end Tile



-- Prove2me | solution 1 for Tile.Witness.T18.FiniteProduces.exists_reachableShape
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:42:31.136978+00:00
-- url     : https://prove2.me/submissions/62068e6c-15a9-4f3e-928a-577947bc1f0f

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Theorems.hex_25.hex_92.Thm_Tile_Witness_T18_bondStrength_eq_two_iff_strongForward
import Theorems.hex_20.hex_23.Thm_Tile_Witness_T18_bottomValue_roleTrack
import Theorems.hex_40.hex_79.Thm_Tile_Witness_T18_roleAt_eq_some_of_bottomValue
import Theorems.hex_55.hex_c6.Thm_Tile_Witness_T18_roleAt_eq_some_of_topValue
import Theorems.hex_2d.hex_53.Thm_Tile_Witness_T18_topValue_roleTrack

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Witness.T18.Audit
section

namespace Tile

namespace Witness

namespace T18

open ATAM

/-- The four page directions exhaust the dimension-generic direction type. -/
theorem direction_eq_page_direction (direction : Geometry.Direction 2) :
    direction = north ∨ direction = east ∨
      direction = south ∨ direction = west := by
  rcases direction with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> simp [north, east, south, west]

end T18

end Witness

end Tile



end

-- source: Tile.Witness.T18.Shape
section

namespace Tile

namespace Witness

namespace T18

open ATAM

@[simp] theorem north_step : north.step = point 0 1 := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp] theorem south_step : south.step = point 0 (-1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp] theorem west_step : west.step = point (-1) 0 := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp]
theorem translate_north (x y : ℤ) :
    Geometry.Position.translate north.step (point x y) = point x (y + 1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨by simp, by
    simp [Geometry.Position.translate]
    omega⟩

@[simp]
theorem translate_south (x y : ℤ) :
    Geometry.Position.translate south.step (point x y) = point x (y - 1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨by simp, by
    simp [Geometry.Position.translate]
    omega⟩

theorem initialShape_valid : initialShape.Valid := trivial

theorem tailValue_roleTrack {tail : TailStage} {p : Geometry.Position 2}
    {role : Role} (hvalue : tailValue tail p = some role) :
    role.track = .tail := by
  cases tail <;> simp [tailValue] at hvalue <;> aesop

theorem tailValue_axis {tail : TailStage} {p : Geometry.Position 2}
    {role : Role} (hvalue : tailValue tail p = some role) :
    0 < p 0 ∧ p 1 = 0 := by
  cases tail <;> simp [tailValue] at hvalue <;> aesop <;> omega

@[simp]
theorem initialShape_assembly : shapeAssembly initialShape = rawSeed := by
  funext p
  by_cases hp : p = Geometry.Position.origin
  · subst p
    simp [shapeAssembly, roleAt]
  · simp [shapeAssembly, roleAt, initialShape, topValue, bottomValue,
      tailValue, hp]

/-- Abstract transitions cannot violate the only cross-branch invariant. -/
theorem Next.valid {before after : Shape} {p : Geometry.Position 2}
    {role : Role} (hnext : Next before p role after)
    (hvalid : before.Valid) : after.Valid := by
  cases hnext <;> simp_all [Shape.Valid]
  all_goals
    rename_i n other tail
    cases tail <;> simp_all

end T18

end Witness

end Tile



end

-- source: Tile.ATAM.Replay
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- One explicitly oriented predecessor bond reaching the system threshold
enables a fresh inventory tile at any temperature. -/
theorem CanAttach.of_thresholdRouteStep (S : System d Label)
    (current : S.State)
    {parent child : Geometry.Position d × TileType d (GluePort Label)}
    (hparent : current.1 parent.1 = some parent.2)
    (hchildInventory : child.2 ∈ S.tileSet)
    (hchildFree : Configuration.Vacant current.1 child.1)
    (hroute : ThresholdRouteStep S.temperature
      S.glue.interactionLaw parent child) :
    S.CanAttach current child.1 child.2 := by
  rcases hroute with ⟨direction, hposition, hstrength⟩
  refine ⟨hchildInventory,
    enabledAt_of_singleSideSufficient hchildFree ⟨direction, ?_⟩⟩
  unfold contribution
  rw [hposition, hparent]
  exact hstrength

end System

end ATAM

end Tile



end

-- source: Tile.Witness.T18.ShapeDynamics
section

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem position_eq_of_coordinates {p : Geometry.Position 2}
    {x y : ℤ} (hx : p 0 = x) (hy : p 1 = y) : p = point x y := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨hx, hy⟩

/-- Extending the horizontal interval by one changes exactly its new endpoint.
-/
theorem topArmValue_succ (n : ℕ) :
    topArmValue (n + 1) =
      Configuration.place (topArmValue n) (point (n + 1) 3)
        .topArmRepeat := by
  funext p
  by_cases hp : p = point (n + 1) 3
  · subst p
    simp [topArmValue, Configuration.place]
    omega
  · have hinterval :
        (p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ ((n + 1 : ℕ) : ℤ)) ↔
          (p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ)) := by
      constructor
      · rintro ⟨hy, hlower, hupper⟩
        refine ⟨hy, hlower, ?_⟩
        have hne : p 0 ≠ ((n + 1 : ℕ) : ℤ) := by
          intro hx
          apply hp
          exact position_eq_of_coordinates hx hy
        omega
      · rintro ⟨hy, hlower, hupper⟩
        exact ⟨hy, hlower, by omega⟩
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [hcast] at hinterval
    simp [topArmValue, Configuration.place, hp, hinterval]

theorem bottomArmValue_succ (n : ℕ) :
    bottomArmValue (n + 1) =
      Configuration.place (bottomArmValue n) (point (n + 1) (-3))
        .bottomArmRepeat := by
  funext p
  by_cases hp : p = point (n + 1) (-3)
  · subst p
    simp [bottomArmValue, Configuration.place]
    omega
  · have hinterval :
        (p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ ((n + 1 : ℕ) : ℤ)) ↔
          (p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ)) := by
      constructor
      · rintro ⟨hy, hlower, hupper⟩
        refine ⟨hy, hlower, ?_⟩
        have hne : p 0 ≠ ((n + 1 : ℕ) : ℤ) := by
          intro hx
          apply hp
          exact position_eq_of_coordinates hx hy
        omega
      · rintro ⟨hy, hlower, hupper⟩
        exact ⟨hy, hlower, by omega⟩
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [hcast] at hinterval
    simp [bottomArmValue, Configuration.place, hp, hinterval]

theorem topValue_start_stem0 :
    topValue .stem0 =
      Configuration.place (topValue .start) (point 0 1) .topArm0 := by
  funext p
  by_cases hp : p = point 0 1 <;>
    simp [topValue, Configuration.place, hp]

theorem topValue_stem0_stem1 :
    topValue .stem1 =
      Configuration.place (topValue .stem0) (point 0 2) .topArm1 := by
  funext p
  by_cases hp : p = point 0 2 <;>
    simp [topValue, Configuration.place, hp]

theorem topValue_stem1_open :
    topValue (.open 0) =
      Configuration.place (topValue .stem1) (point 0 3) .topArmTurn := by
  funext p
  by_cases hp : p = point 0 3
  · subst p
    simp [topValue, topArmValue, Configuration.place]
  · have hinterval :
        ¬(p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (0 : ℤ)) := by omega
    simp [topValue, topArmValue, Configuration.place, hp, hinterval]

theorem topValue_open_repeat (n : ℕ) :
    topValue (.open (n + 1)) =
      Configuration.place (topValue (.open n)) (point (n + 1) 3)
        .topArmRepeat :=
  topArmValue_succ n

theorem topValue_open_turn (n : ℕ) :
    topValue (.turn n) =
      Configuration.place (topValue (.open n)) (point (n + 1) 3)
        .topFingerTurn := by
  funext p
  by_cases hp : p = point (n + 1) 3
  · subst p
    simp [topValue, Configuration.place]
  · simp [topValue, Configuration.place, hp]

theorem topValue_turn_mid (n : ℕ) :
    topValue (.mid n) =
      Configuration.place (topValue (.turn n)) (point (n + 1) 2)
        .topFingerMid := by
  funext p
  by_cases hp : p = point (n + 1) 2 <;>
    simp [topValue, Configuration.place, hp]

theorem topValue_mid_tip (n : ℕ) :
    topValue (.tip n) =
      Configuration.place (topValue (.mid n)) (point (n + 1) 1)
        .topFingerTip := by
  funext p
  by_cases hp : p = point (n + 1) 1 <;>
    simp [topValue, Configuration.place, hp]

theorem bottomValue_start_stem0 :
    bottomValue .stem0 =
      Configuration.place (bottomValue .start) (point 0 (-1))
        .bottomArm0 := by
  funext p
  by_cases hp : p = point 0 (-1) <;>
    simp [bottomValue, Configuration.place, hp]

theorem bottomValue_stem0_stem1 :
    bottomValue .stem1 =
      Configuration.place (bottomValue .stem0) (point 0 (-2))
        .bottomArm1 := by
  funext p
  by_cases hp : p = point 0 (-2) <;>
    simp [bottomValue, Configuration.place, hp]

theorem bottomValue_stem1_open :
    bottomValue (.open 0) =
      Configuration.place (bottomValue .stem1) (point 0 (-3))
        .bottomArmTurn := by
  funext p
  by_cases hp : p = point 0 (-3)
  · subst p
    simp [bottomValue, bottomArmValue, Configuration.place]
  · have hinterval :
        ¬(p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (0 : ℤ)) := by omega
    simp [bottomValue, bottomArmValue, Configuration.place, hp, hinterval]

theorem bottomValue_open_repeat (n : ℕ) :
    bottomValue (.open (n + 1)) =
      Configuration.place (bottomValue (.open n))
        (point (n + 1) (-3)) .bottomArmRepeat :=
  bottomArmValue_succ n

theorem bottomValue_open_turn (n : ℕ) :
    bottomValue (.turn n) =
      Configuration.place (bottomValue (.open n))
        (point (n + 1) (-3)) .bottomFingerTurn := by
  funext p
  by_cases hp : p = point (n + 1) (-3)
  · subst p
    simp [bottomValue, Configuration.place]
  · simp [bottomValue, Configuration.place, hp]

theorem bottomValue_turn_mid (n : ℕ) :
    bottomValue (.mid n) =
      Configuration.place (bottomValue (.turn n))
        (point (n + 1) (-2)) .bottomFingerMid := by
  funext p
  by_cases hp : p = point (n + 1) (-2) <;>
    simp [bottomValue, Configuration.place, hp]

theorem bottomValue_mid_tip (n : ℕ) :
    bottomValue (.tip n) =
      Configuration.place (bottomValue (.mid n))
        (point (n + 1) (-1)) .bottomFingerTip := by
  funext p
  by_cases hp : p = point (n + 1) (-1) <;>
    simp [bottomValue, Configuration.place, hp]

theorem tailValue_absent_key (n : ℕ) :
    tailValue (.key n) =
      Configuration.place (tailValue .absent) (point (n + 1) 0)
        .keystone := by
  funext p
  by_cases hp : p = point (n + 1) 0 <;>
    simp [tailValue, Configuration.place, hp]

theorem tailValue_key_pole (n : ℕ) :
    tailValue (.pole n) =
      Configuration.place (tailValue (.key n)) (point (n + 2) 0)
        .flagpole := by
  funext p
  by_cases hp : p = point (n + 2) 0 <;>
    simp [tailValue, Configuration.place, hp]

theorem tailValue_pole_flag (n : ℕ) :
    tailValue (.flag n) =
      Configuration.place (tailValue (.pole n)) (point (n + 3) 0) .flag := by
  funext p
  by_cases hp : p = point (n + 3) 0 <;>
    simp [tailValue, Configuration.place, hp]

/-- Upper-branch support lies strictly above the x-axis. -/
theorem topValue_eq_none_of_nonpositive (branch : Branch)
    (p : Geometry.Position 2) (hy : p 1 ≤ 0) : topValue branch p = none := by
  have h1 (x : ℤ) : p ≠ point x 1 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h2 (x : ℤ) : p ≠ point x 2 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h3 (x : ℤ) : p ≠ point x 3 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have hrow : p 1 ≠ 3 := by omega
  cases branch <;> simp [topValue, topArmValue, h1, h2, h3, hrow]

/-- Lower-branch support lies strictly below the x-axis. -/
theorem bottomValue_eq_none_of_nonnegative (branch : Branch)
    (p : Geometry.Position 2) (hy : 0 ≤ p 1) : bottomValue branch p = none := by
  have h1 (x : ℤ) : p ≠ point x (-1) := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h2 (x : ℤ) : p ≠ point x (-2) := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h3 (x : ℤ) : p ≠ point x (-3) := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have hrow : p 1 ≠ -3 := by omega
  cases branch <;> simp [bottomValue, bottomArmValue, h1, h2, h3, hrow]

/-- Tail support lies on the x-axis. -/
theorem tailValue_eq_none_of_second_ne_zero (tail : TailStage)
    (p : Geometry.Position 2) (hy : p 1 ≠ 0) : tailValue tail p = none := by
  have hpoint (x : ℤ) : p ≠ point x 0 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    exact hy hcoord
  cases tail <;> simp [tailValue, hpoint]

/-- A tail value is visible because both arm tracks are off the axis. -/
theorem roleAt_eq_some_of_tailValue {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : tailValue shape.tail p = some role) :
    roleAt shape p = some role := by
  have haxis := tailValue_axis hvalue
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 0
    simp at this
    omega
  have htop := topValue_eq_none_of_nonpositive shape.top p (by omega)
  have hbottom := bottomValue_eq_none_of_nonnegative shape.bottom p (by omega)
  simp [roleAt, horigin, htop, hbottom, hvalue]

/-- Reading strictly above the horizontal axis consults only the upper-track
map. -/
theorem roleAt_eq_topValue_of_second_positive (shape : Shape)
    (p : Geometry.Position 2) (hy : 0 < p 1) :
    roleAt shape p = topValue shape.top p := by
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 1
    simp at this
    omega
  cases htop : topValue shape.top p with
  | some role => simp [roleAt, horigin, htop]
  | none =>
      have hbottom := bottomValue_eq_none_of_nonnegative shape.bottom p
        (by omega)
      have htail := tailValue_eq_none_of_second_ne_zero shape.tail p
        (by omega)
      simp [roleAt, horigin, htop, hbottom, htail]

/-- Reading strictly below the horizontal axis consults only the lower-track
map. -/
theorem roleAt_eq_bottomValue_of_second_negative (shape : Shape)
    (p : Geometry.Position 2) (hy : p 1 < 0) :
    roleAt shape p = bottomValue shape.bottom p := by
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 1
    simp at this
    omega
  have htop := topValue_eq_none_of_nonpositive shape.top p (by omega)
  cases hbottom : bottomValue shape.bottom p with
  | some role => simp [roleAt, horigin, htop, hbottom]
  | none =>
      have htail := tailValue_eq_none_of_second_ne_zero shape.tail p
        (by omega)
      simp [roleAt, horigin, htop, hbottom, htail]

@[simp]
theorem roleAt_point_top_three (shape : Shape) (x : ℤ) :
    roleAt shape (point x 3) = topValue shape.top (point x 3) :=
  roleAt_eq_topValue_of_second_positive shape _ (by simp)

@[simp]
theorem roleAt_point_bottom_three (shape : Shape) (x : ℤ) :
    roleAt shape (point x (-3)) = bottomValue shape.bottom (point x (-3)) :=
  roleAt_eq_bottomValue_of_second_negative shape _ (by simp)

/-- Reading a role tagged as upper-track from `roleAt` recovers the upper
branch value; unrelated tracks are ruled out by their finite tags. -/
theorem topValue_eq_some_of_roleAt {shape : Shape}
    {p : Geometry.Position 2} {role : Role} (htrack : role.track = .top)
    (hrole : roleAt shape p = some role) :
    topValue shape.top p = some role := by
  by_cases horigin : p = Geometry.Position.origin
  · subst p
    have hseed : role = .seed := by simpa [roleAt] using hrole.symm
    subst role
    contradiction
  · cases htop : topValue shape.top p with
    | some found =>
        have hfound : found = role := by
          simpa [roleAt, horigin, htop] using hrole
        simpa [hfound] using htop
    | none =>
        cases hbottom : bottomValue shape.bottom p with
        | some found =>
            have hfound : found = role := by
              simpa [roleAt, horigin, htop, hbottom] using hrole
            have hfoundTrack := bottomValue_roleTrack hbottom
            rw [hfound, htrack] at hfoundTrack
            contradiction
        | none =>
            cases htail : tailValue shape.tail p with
            | none => simp [roleAt, horigin, htop, hbottom, htail] at hrole
            | some found =>
                have hfound : found = role := by
                  simpa [roleAt, horigin, htop, hbottom, htail] using hrole
                have hfoundTrack := tailValue_roleTrack htail
                rw [hfound, htrack] at hfoundTrack
                contradiction

theorem bottomValue_eq_some_of_roleAt {shape : Shape}
    {p : Geometry.Position 2} {role : Role} (htrack : role.track = .bottom)
    (hrole : roleAt shape p = some role) :
    bottomValue shape.bottom p = some role := by
  by_cases horigin : p = Geometry.Position.origin
  · subst p
    have hseed : role = .seed := by simpa [roleAt] using hrole.symm
    subst role
    contradiction
  · cases htop : topValue shape.top p with
    | some found =>
        have hfound : found = role := by
          simpa [roleAt, horigin, htop] using hrole
        have hfoundTrack := topValue_roleTrack htop
        rw [hfound, htrack] at hfoundTrack
        contradiction
    | none =>
        cases hbottom : bottomValue shape.bottom p with
        | some found =>
            have hfound : found = role := by
              simpa [roleAt, horigin, htop, hbottom] using hrole
            simpa [hfound] using hbottom
        | none =>
            cases htail : tailValue shape.tail p with
            | none => simp [roleAt, horigin, htop, hbottom, htail] at hrole
            | some found =>
                have hfound : found = role := by
                  simpa [roleAt, horigin, htop, hbottom, htail] using hrole
                have hfoundTrack := tailValue_roleTrack htail
                rw [hfound, htrack] at hfoundTrack
                contradiction

theorem tailValue_eq_some_of_roleAt {shape : Shape}
    {p : Geometry.Position 2} {role : Role} (htrack : role.track = .tail)
    (hrole : roleAt shape p = some role) :
    tailValue shape.tail p = some role := by
  by_cases horigin : p = Geometry.Position.origin
  · subst p
    have hseed : role = .seed := by simpa [roleAt] using hrole.symm
    subst role
    contradiction
  · cases htop : topValue shape.top p with
    | some found =>
        have hfound : found = role := by
          simpa [roleAt, horigin, htop] using hrole
        have hfoundTrack := topValue_roleTrack htop
        rw [hfound, htrack] at hfoundTrack
        contradiction
    | none =>
        cases hbottom : bottomValue shape.bottom p with
        | some found =>
            have hfound : found = role := by
              simpa [roleAt, horigin, htop, hbottom] using hrole
            have hfoundTrack := bottomValue_roleTrack hbottom
            rw [hfound, htrack] at hfoundTrack
            contradiction
        | none =>
            simpa [roleAt, horigin, htop, hbottom] using hrole

theorem topArm0_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topArm0) : p = point 0 1 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topArm1_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topArm1) : p = point 0 2 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topArmTurn_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topArmTurn) : p = point 0 3 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topArmRepeat_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topArmRepeat) :
    ∃ n, (branch = .open n ∨ branch = .turn n ∨ branch = .mid n ∨
      branch = .tip n) ∧ p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ) := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topFingerTurn_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topFingerTurn) :
    ∃ n, (branch = .turn n ∨ branch = .mid n ∨ branch = .tip n) ∧
      p = point (n + 1) 3 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topFingerMid_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topFingerMid) :
    ∃ n, (branch = .mid n ∨ branch = .tip n) ∧
      p = point (n + 1) 2 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topValue_eq_topFingerTip_iff (branch : Branch)
    (p : Geometry.Position 2) :
    topValue branch p = some .topFingerTip ↔
      ∃ n, branch = .tip n ∧ p = point (n + 1) 1 := by
  constructor
  · intro hvalue
    cases branch <;> simp only [topValue, topArmValue] at hvalue
    all_goals repeat' first | split at hvalue
    all_goals simp_all
  · rintro ⟨n, rfl, rfl⟩
    simp [topValue]

theorem bottomArm0_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomArm0) :
    p = point 0 (-1) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomArm1_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomArm1) :
    p = point 0 (-2) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomArmTurn_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomArmTurn) :
    p = point 0 (-3) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomArmRepeat_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomArmRepeat) :
    ∃ n, (branch = .open n ∨ branch = .turn n ∨ branch = .mid n ∨
      branch = .tip n) ∧ p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomFingerTurn_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomFingerTurn) :
    ∃ n, (branch = .turn n ∨ branch = .mid n ∨ branch = .tip n) ∧
      p = point (n + 1) (-3) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomFingerMid_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomFingerMid) :
    ∃ n, (branch = .mid n ∨ branch = .tip n) ∧
      p = point (n + 1) (-2) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomValue_eq_bottomFingerTip_iff (branch : Branch)
    (p : Geometry.Position 2) :
    bottomValue branch p = some .bottomFingerTip ↔
      ∃ n, branch = .tip n ∧ p = point (n + 1) (-1) := by
  constructor
  · intro hvalue
    cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
    all_goals repeat' first | split at hvalue
    all_goals simp_all
  · rintro ⟨n, rfl, rfl⟩
    simp [bottomValue]

theorem keystone_tailSupport {tail : TailStage}
    {p : Geometry.Position 2}
    (hvalue : tailValue tail p = some .keystone) :
    ∃ n, (tail = .key n ∨ tail = .pole n ∨ tail = .flag n) ∧
      p = point (n + 1) 0 := by
  cases tail <;> simp only [tailValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem flagpole_tailSupport {tail : TailStage}
    {p : Geometry.Position 2}
    (hvalue : tailValue tail p = some .flagpole) :
    ∃ n, (tail = .pole n ∨ tail = .flag n) ∧
      p = point (n + 2) 0 := by
  cases tail <;> simp only [tailValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

/-- Vacuity of the combined role map projects to the upper track.  This is
the negative counterpart of `roleAt_eq_some_of_topValue`: a diagram cell
cannot be visually empty while an upper-track tile occupies it. -/
theorem topValue_eq_none_of_roleAt_eq_none {shape : Shape}
    {p : Geometry.Position 2} (hrole : roleAt shape p = none) :
    topValue shape.top p = none := by
  cases htop : topValue shape.top p with
  | none => rfl
  | some role =>
      have hvisible := roleAt_eq_some_of_topValue htop
      rw [hrole] at hvisible
      contradiction

/-- Vacuity of the combined role map projects to the lower track. -/
theorem bottomValue_eq_none_of_roleAt_eq_none {shape : Shape}
    {p : Geometry.Position 2} (hrole : roleAt shape p = none) :
    bottomValue shape.bottom p = none := by
  cases hbottom : bottomValue shape.bottom p with
  | none => rfl
  | some role =>
      have hvisible := roleAt_eq_some_of_bottomValue hbottom
      rw [hrole] at hvisible
      contradiction

/-- Vacuity of the combined role map projects to the tail track. -/
theorem tailValue_eq_none_of_roleAt_eq_none {shape : Shape}
    {p : Geometry.Position 2} (hrole : roleAt shape p = none) :
    tailValue shape.tail p = none := by
  cases htail : tailValue shape.tail p with
  | none => rfl
  | some role =>
      have hvisible := roleAt_eq_some_of_tailValue htail
      rw [hrole] at hvisible
      contradiction

/-- The distinguished seed role occurs at exactly the lattice origin.  This
is the coordinate meaning of the seed marker in the schematic figure. -/
@[simp]
theorem roleAt_eq_seed_iff {shape : Shape} {p : Geometry.Position 2} :
    roleAt shape p = some .seed ↔ p = Geometry.Position.origin := by
  constructor
  · intro hseed
    by_contra horigin
    rw [roleAt, if_neg horigin] at hseed
    cases htop : topValue shape.top p with
    | some role =>
        have hrole : role = .seed := by simpa [htop] using hseed
        have htrack := topValue_roleTrack htop
        subst role
        contradiction
    | none =>
        rw [htop] at hseed
        cases hbottom : bottomValue shape.bottom p with
        | some role =>
            have hrole : role = .seed := by simpa [hbottom] using hseed
            have htrack := bottomValue_roleTrack hbottom
            subst role
            contradiction
        | none =>
            rw [hbottom] at hseed
            cases htail : tailValue shape.tail p with
            | none => simp [htail] at hseed
            | some role =>
                have hrole : role = .seed := by simpa [htail] using hseed
                have htrack := tailValue_roleTrack htail
                subst role
                contradiction
  · rintro rfl
    simp [roleAt]

theorem roleAt_eq_none_above (top bottom : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (hy : 0 < p 1)
    (htop : topValue top p = none) :
    roleAt ⟨top, bottom, tail⟩ p = none := by
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have hbottom := bottomValue_eq_none_of_nonnegative bottom p (by omega)
  have htail := tailValue_eq_none_of_second_ne_zero tail p (by omega)
  simp [roleAt, horigin, htop, hbottom, htail]

theorem roleAt_eq_none_below (top bottom : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (hy : p 1 < 0)
    (hbottom : bottomValue bottom p = none) :
    roleAt ⟨top, bottom, tail⟩ p = none := by
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have htop := topValue_eq_none_of_nonpositive top p (by omega)
  have htail := tailValue_eq_none_of_second_ne_zero tail p (by omega)
  simp [roleAt, horigin, htop, hbottom, htail]

/-- The source cell advertised by every control transition is genuinely
vacant in the preceding role map.  This is the formal no-overlap fact hidden
by the separated tracks in Figure 4. -/
theorem Next.roleAt_before_target_eq_none {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) : roleAt before p = none := by
  cases hnext with
  | topStem0 bottom tail =>
      exact roleAt_eq_none_above .start bottom tail (point 0 1) (by simp)
        (by simp [topValue])
  | topStem1 bottom tail =>
      exact roleAt_eq_none_above .stem0 bottom tail (point 0 2) (by simp)
        (by simp [topValue])
  | topOpen bottom tail =>
      exact roleAt_eq_none_above .stem1 bottom tail (point 0 3) (by simp)
        (by simp [topValue])
  | topRepeat n bottom tail =>
      apply roleAt_eq_none_above (.open n) bottom tail (point (n + 1) 3)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | topTurn n bottom tail =>
      apply roleAt_eq_none_above (.open n) bottom tail (point (n + 1) 3)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | topMid n bottom tail =>
      apply roleAt_eq_none_above (.turn n) bottom tail (point (n + 1) 2)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | topTip n bottom tail =>
      apply roleAt_eq_none_above (.mid n) bottom tail (point (n + 1) 1)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | bottomStem0 top tail =>
      exact roleAt_eq_none_below top .start tail (point 0 (-1)) (by simp)
        (by simp [bottomValue])
  | bottomStem1 top tail =>
      exact roleAt_eq_none_below top .stem0 tail (point 0 (-2)) (by simp)
        (by simp [bottomValue])
  | bottomOpen top tail =>
      exact roleAt_eq_none_below top .stem1 tail (point 0 (-3)) (by simp)
        (by simp [bottomValue])
  | bottomRepeat n top tail =>
      apply roleAt_eq_none_below top (.open n) tail (point (n + 1) (-3))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | bottomTurn n top tail =>
      apply roleAt_eq_none_below top (.open n) tail (point (n + 1) (-3))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | bottomMid n top tail =>
      apply roleAt_eq_none_below top (.turn n) tail (point (n + 1) (-2))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | bottomTip n top tail =>
      apply roleAt_eq_none_below top (.mid n) tail (point (n + 1) (-1))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | key n =>
      have horigin : point (n + 1) 0 ≠ Geometry.Position.origin := by
        simp <;> omega
      have htop := topValue_eq_none_of_nonpositive (.tip n) (point (n + 1) 0) (by simp)
      have hbottom := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 1) 0) (by simp)
      simp [roleAt, horigin, htop, hbottom, tailValue]
  | pole n =>
      have horigin : point (n + 2) 0 ≠ Geometry.Position.origin := by
        simp <;> omega
      have htop := topValue_eq_none_of_nonpositive (.tip n) (point (n + 2) 0) (by simp)
      have hbottom := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 2) 0) (by simp)
      have htail : tailValue (.key n) (point (n + 2) 0) = none := by
        simp [tailValue] <;> omega
      simp [roleAt, horigin, htop, hbottom, htail]
  | flag n =>
      have horigin : point (n + 3) 0 ≠ Geometry.Position.origin := by
        simp <;> omega
      have htop := topValue_eq_none_of_nonpositive (.tip n) (point (n + 3) 0) (by simp)
      have hbottom := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 3) 0) (by simp)
      have htail : tailValue (.pole n) (point (n + 3) 0) = none := by
        simp [tailValue] <;> omega
      simp [roleAt, horigin, htop, hbottom, htail]

theorem Next.shapeAssembly_before_vacant {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) :
    Configuration.Vacant (shapeAssembly before) p := by
  unfold Configuration.Vacant shapeAssembly
  rw [hnext.roleAt_before_target_eq_none]
  rfl

theorem roleAt_top_place (top top' bottom : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (role : Role)
    (hp : p ≠ Geometry.Position.origin)
    (htop : topValue top' = Configuration.place (topValue top) p role) :
    roleAt ⟨top', bottom, tail⟩ =
      Configuration.place (roleAt ⟨top, bottom, tail⟩) p role := by
  funext q
  by_cases hqp : q = p
  · subst q
    have hvalue := congrFun htop p
    simp [Configuration.place] at hvalue
    simp [roleAt, hp, hvalue, Configuration.place]
  · have hvalue := congrFun htop q
    rw [Configuration.place_of_ne _ _ hqp] at hvalue
    simp [roleAt, Configuration.place, hqp, hvalue]

theorem roleAt_bottom_place (top bottom bottom' : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (role : Role)
    (hp : p ≠ Geometry.Position.origin)
    (htop : topValue top p = none)
    (hbottom : bottomValue bottom' =
      Configuration.place (bottomValue bottom) p role) :
    roleAt ⟨top, bottom', tail⟩ =
      Configuration.place (roleAt ⟨top, bottom, tail⟩) p role := by
  funext q
  by_cases hqp : q = p
  · subst q
    have hvalue := congrFun hbottom p
    simp [Configuration.place] at hvalue
    simp [roleAt, hp, htop, hvalue, Configuration.place]
  · have hvalue := congrFun hbottom q
    rw [Configuration.place_of_ne _ _ hqp] at hvalue
    simp [roleAt, Configuration.place, hqp, hvalue]

theorem roleAt_tail_place (top bottom : Branch)
    (tail tail' : TailStage) (p : Geometry.Position 2) (role : Role)
    (hp : p ≠ Geometry.Position.origin)
    (htop : topValue top p = none)
    (hbottom : bottomValue bottom p = none)
    (htail : tailValue tail' = Configuration.place (tailValue tail) p role) :
    roleAt ⟨top, bottom, tail'⟩ =
      Configuration.place (roleAt ⟨top, bottom, tail⟩) p role := by
  funext q
  by_cases hqp : q = p
  · subst q
    have hvalue := congrFun htail p
    simp [Configuration.place] at hvalue
    simp [roleAt, hp, htop, hbottom, hvalue, Configuration.place]
  · have hvalue := congrFun htail q
    rw [Configuration.place_of_ne _ _ hqp] at hvalue
    simp [roleAt, Configuration.place, hqp, hvalue]

/-- Every abstract transition changes the role map at exactly its labeled
cell. -/
theorem Next.roleAt_place {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) :
    roleAt after = Configuration.place (roleAt before) p role := by
  cases hnext with
  | topStem0 bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) topValue_start_stem0
  | topStem1 bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) topValue_stem0_stem1
  | topOpen bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) topValue_stem1_open
  | topRepeat n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_open_repeat n)
  | topTurn n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_open_turn n)
  | topMid n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_turn_mid n)
  | topTip n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_mid_tip n)
  | bottomStem0 top tail =>
      exact roleAt_bottom_place top .start .stem0 tail (point 0 (-1))
        .bottomArm0 (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        bottomValue_start_stem0
  | bottomStem1 top tail =>
      exact roleAt_bottom_place top .stem0 .stem1 tail (point 0 (-2))
        .bottomArm1 (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        bottomValue_stem0_stem1
  | bottomOpen top tail =>
      exact roleAt_bottom_place top .stem1 (.open 0) tail (point 0 (-3))
        .bottomArmTurn (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        bottomValue_stem1_open
  | bottomRepeat n top tail =>
      exact roleAt_bottom_place top (.open n) (.open (n + 1)) tail
        (point (n + 1) (-3)) .bottomArmRepeat (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_open_repeat n)
  | bottomTurn n top tail =>
      exact roleAt_bottom_place top (.open n) (.turn n) tail
        (point (n + 1) (-3)) .bottomFingerTurn (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_open_turn n)
  | bottomMid n top tail =>
      exact roleAt_bottom_place top (.turn n) (.mid n) tail
        (point (n + 1) (-2)) .bottomFingerMid (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_turn_mid n)
  | bottomTip n top tail =>
      exact roleAt_bottom_place top (.mid n) (.tip n) tail
        (point (n + 1) (-1)) .bottomFingerTip (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_mid_tip n)
  | key n =>
      exact roleAt_tail_place (.tip n) (.tip n) .absent (.key n)
        (point (n + 1) 0) .keystone (by simp; omega)
        (topValue_eq_none_of_nonpositive (.tip n) _ (by simp))
        (bottomValue_eq_none_of_nonnegative (.tip n) _ (by simp))
        (tailValue_absent_key n)
  | pole n =>
      exact roleAt_tail_place (.tip n) (.tip n) (.key n) (.pole n)
        (point (n + 2) 0) .flagpole (by simp; omega)
        (topValue_eq_none_of_nonpositive (.tip n) _ (by simp))
        (bottomValue_eq_none_of_nonnegative (.tip n) _ (by simp))
        (tailValue_key_pole n)
  | flag n =>
      exact roleAt_tail_place (.tip n) (.tip n) (.pole n) (.flag n)
        (point (n + 3) 0) .flag (by simp; omega)
        (topValue_eq_none_of_nonpositive (.tip n) _ (by simp))
        (bottomValue_eq_none_of_nonnegative (.tip n) _ (by simp))
        (tailValue_pole_flag n)

/-- Mapping roles to their literal tile records turns the preceding role-map
equation into the exact raw-assembly update equation. -/
theorem Next.shapeAssembly_place {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) :
    shapeAssembly after = (shapeAssembly before).place p (tile role) := by
  funext q
  have hroles := congrFun hnext.roleAt_place q
  by_cases hqp : q = p
  · subst q
    have hroleAfter : roleAt after p = some role := by
      rw [hnext.roleAt_place]
      exact Configuration.place_same _ _ _
    simp [shapeAssembly, hroleAfter, Configuration.place]
  · rw [Configuration.place_of_ne _ _ hqp] at hroles
    simp [shapeAssembly, Configuration.place, hqp, hroles]

end T18

end Witness

end Tile



end

-- source: Tile.Witness.T18.Production
section

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem canAttach_of_strongRoute (current : system.State)
    {before : Shape} {p parent : Geometry.Position 2}
    {role parentRole : Role}
    (hcurrent : current.1 = shapeAssembly before)
    (hfree : Configuration.Vacant (shapeAssembly before) p)
    (hparent : shapeAssembly before parent = some (tile parentRole))
    (hroute : ThresholdRouteStep system.temperature
      system.glue.interactionLaw (parent, tile parentRole) (p, tile role)) :
    system.CanAttach current p (tile role) := by
  refine ATAM.System.CanAttach.of_thresholdRouteStep system current
    (parent := (parent, tile parentRole)) (child := (p, tile role)) ?_ ?_ ?_ ?_
  · rw [hcurrent]
    exact hparent
  · exact tile_mem_tileSet role
  · rw [hcurrent]
    exact hfree
  · exact hroute

theorem strongRoute (parent child : Geometry.Position 2)
    (parentRole childRole : Role) (direction : Geometry.Direction 2)
    (hposition : Geometry.Position.translate direction.step child = parent)
    (hstrength : 2 ≤ bondStrength gluePhysics.interactionLaw
      (tile childRole) (tile parentRole) direction) :
    ThresholdRouteStep system.temperature system.glue.interactionLaw
      (parent, tile parentRole) (child, tile childRole) := by
  exact ⟨direction, hposition, by simpa [system] using hstrength⟩

theorem horizontalTopParent_zero (bottom : Branch) (tail : TailStage) :
    shapeAssembly ⟨.open 0, bottom, tail⟩ (point 0 3) =
      some (tile .topArmTurn) := by
  simp [shapeAssembly, roleAt, topValue, topArmValue]

theorem horizontalTopParent_succ (n : ℕ) (bottom : Branch)
    (tail : TailStage) :
    shapeAssembly ⟨.open (n + 1), bottom, tail⟩ (point (n + 1) 3) =
      some (tile .topArmRepeat) := by
  have hne : (n : ℤ) + 1 ≠ 0 := by omega
  simp [shapeAssembly, roleAt, topValue, topArmValue, hne]

theorem horizontalBottomParent_zero (top : Branch) (tail : TailStage) :
    shapeAssembly ⟨top, .open 0, tail⟩ (point 0 (-3)) =
      some (tile .bottomArmTurn) := by
  have htop := topValue_eq_none_of_nonpositive top (point 0 (-3)) (by simp)
  simp [shapeAssembly, roleAt, htop, bottomValue, bottomArmValue]

theorem horizontalBottomParent_succ (n : ℕ) (top : Branch)
    (tail : TailStage) :
    shapeAssembly ⟨top, .open (n + 1), tail⟩ (point (n + 1) (-3)) =
      some (tile .bottomArmRepeat) := by
  have hne : (n : ℤ) + 1 ≠ 0 := by omega
  have htop := topValue_eq_none_of_nonpositive top (point (n + 1) (-3)) (by simp)
  simp [shapeAssembly, roleAt, htop, bottomValue, bottomArmValue, hne]

/-- Every advertised Figure-4 transition is enabled in any legal state whose
raw assembly is its source normal form. -/
theorem Next.canAttach {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (current : system.State)
    (hcurrent : current.1 = shapeAssembly before) :
    system.CanAttach current p (tile role) := by
  have hfree := hnext.shapeAssembly_before_vacant
  cases hnext with
  | topStem0 bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := Geometry.Position.origin) (parentRole := .seed)
      · simp [shapeAssembly, roleAt]
      · apply strongRoute Geometry.Position.origin (point 0 1)
          .seed .topArm0 south
        · simp
        · decide
  | topStem1 bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 1) (parentRole := .topArm0)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point 0 1) (point 0 2)
          .topArm0 .topArm1 south
        · simp
        · decide
  | topOpen bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 2) (parentRole := .topArm1)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point 0 2) (point 0 3)
          .topArm1 .topArmTurn south
        · simp
        · decide
  | topRepeat n bottom tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 3) (parentRole := .topArmTurn)
          · exact horizontalTopParent_zero bottom tail
          · apply strongRoute (point 0 3) (point 1 3)
              .topArmTurn .topArmRepeat west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) 3) (parentRole := .topArmRepeat)
          · exact horizontalTopParent_succ n bottom tail
          · apply strongRoute (point (n + 1) 3) (point (n + 2) 3)
              .topArmRepeat .topArmRepeat west
            · simp
              omega
            · decide
  | topTurn n bottom tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 3) (parentRole := .topArmTurn)
          · exact horizontalTopParent_zero bottom tail
          · apply strongRoute (point 0 3) (point 1 3)
              .topArmTurn .topFingerTurn west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) 3) (parentRole := .topArmRepeat)
          · exact horizontalTopParent_succ n bottom tail
          · apply strongRoute (point (n + 1) 3) (point (n + 2) 3)
              .topArmRepeat .topFingerTurn west
            · simp
              omega
            · decide
  | topMid n bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) 3) (parentRole := .topFingerTurn)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point (n + 1) 3) (point (n + 1) 2)
          .topFingerTurn .topFingerMid north
        · simp
        · decide
  | topTip n bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) 2) (parentRole := .topFingerMid)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point (n + 1) 2) (point (n + 1) 1)
          .topFingerMid .topFingerTip north
        · simp
        · decide
  | bottomStem0 top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := Geometry.Position.origin) (parentRole := .seed)
      · simp [shapeAssembly, roleAt]
      · apply strongRoute Geometry.Position.origin (point 0 (-1))
          .seed .bottomArm0 north
        · simp
        · decide
  | bottomStem1 top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 (-1)) (parentRole := .bottomArm0)
      · have htop := topValue_eq_none_of_nonpositive top (point 0 (-1)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point 0 (-1)) (point 0 (-2))
          .bottomArm0 .bottomArm1 north
        · simp
        · decide
  | bottomOpen top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 (-2)) (parentRole := .bottomArm1)
      · have htop := topValue_eq_none_of_nonpositive top (point 0 (-2)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point 0 (-2)) (point 0 (-3))
          .bottomArm1 .bottomArmTurn north
        · simp
        · decide
  | bottomRepeat n top tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 (-3)) (parentRole := .bottomArmTurn)
          · exact horizontalBottomParent_zero top tail
          · apply strongRoute (point 0 (-3)) (point 1 (-3))
              .bottomArmTurn .bottomArmRepeat west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) (-3)) (parentRole := .bottomArmRepeat)
          · exact horizontalBottomParent_succ n top tail
          · apply strongRoute (point (n + 1) (-3)) (point (n + 2) (-3))
              .bottomArmRepeat .bottomArmRepeat west
            · simp
              omega
            · decide
  | bottomTurn n top tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 (-3)) (parentRole := .bottomArmTurn)
          · exact horizontalBottomParent_zero top tail
          · apply strongRoute (point 0 (-3)) (point 1 (-3))
              .bottomArmTurn .bottomFingerTurn west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) (-3)) (parentRole := .bottomArmRepeat)
          · exact horizontalBottomParent_succ n top tail
          · apply strongRoute (point (n + 1) (-3)) (point (n + 2) (-3))
              .bottomArmRepeat .bottomFingerTurn west
            · simp
              omega
            · decide
  | bottomMid n top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) (-3)) (parentRole := .bottomFingerTurn)
      · have htop := topValue_eq_none_of_nonpositive top (point (n + 1) (-3)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point (n + 1) (-3)) (point (n + 1) (-2))
          .bottomFingerTurn .bottomFingerMid south
        · simp
        · decide
  | bottomTip n top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) (-2)) (parentRole := .bottomFingerMid)
      · have htop := topValue_eq_none_of_nonpositive top (point (n + 1) (-2)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point (n + 1) (-2)) (point (n + 1) (-1))
          .bottomFingerMid .bottomFingerTip south
        · simp
        · decide
  | key n =>
      refine ⟨tile_mem_tileSet .keystone, ?_⟩
      refine ⟨by rw [hcurrent]; exact hfree, ?_⟩
      rw [hcurrent]
      change 2 ≤ ∑ direction, contribution gluePhysics.interactionLaw
        (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
        (tile .keystone) direction
      have htop : shapeAssembly ⟨.tip n, .tip n, .absent⟩
          (point (n + 1) 1) = some (tile .topFingerTip) := by
        simp [shapeAssembly, roleAt, topValue]
      have hbottom : shapeAssembly ⟨.tip n, .tip n, .absent⟩
          (point (n + 1) (-1)) = some (tile .bottomFingerTip) := by
        have htopNone := topValue_eq_none_of_nonpositive (.tip n)
          (point (n + 1) (-1)) (by simp)
        simp [shapeAssembly, roleAt, htopNone, bottomValue]
      have hnorth : contribution gluePhysics.interactionLaw
          (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
          (tile .keystone) north = 1 := by
        unfold contribution
        rw [translate_north]
        simp only [zero_add]
        rw [htop]
        decide
      have hsouth : contribution gluePhysics.interactionLaw
          (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
          (tile .keystone) south = 1 := by
        unfold contribution
        rw [translate_south]
        simp only [zero_sub]
        rw [hbottom]
        decide
      have hpair := Finset.add_le_sum
        (s := (Finset.univ : Finset (Geometry.Direction 2)))
        (f := fun direction => contribution gluePhysics.interactionLaw
          (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
          (tile .keystone) direction)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ north)
        (Finset.mem_univ south) (by decide : north ≠ south)
      rw [hnorth, hsouth] at hpair
      exact hpair
  | pole n =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) 0) (parentRole := .keystone)
      · have hpositive : (0 : ℤ) < (n : ℤ) + 1 := by omega
        have htopNone := topValue_eq_none_of_nonpositive (.tip n) (point (n + 1) 0) (by simp)
        have hbottomNone := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 1) 0) (by simp)
        simp [shapeAssembly, roleAt, htopNone, hbottomNone, tailValue, ne_of_gt hpositive]
      · apply strongRoute (point (n + 1) 0) (point (n + 2) 0)
          .keystone .flagpole west
        · simp
          omega
        · decide
  | flag n =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 2) 0) (parentRole := .flagpole)
      · have hpositive : (0 : ℤ) < (n : ℤ) + 2 := by omega
        have htopNone := topValue_eq_none_of_nonpositive (.tip n) (point (n + 2) 0) (by simp)
        have hbottomNone := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 2) 0) (by simp)
        simp [shapeAssembly, roleAt, htopNone, hbottomNone, tailValue, ne_of_gt hpositive]
      · apply strongRoute (point (n + 2) 0) (point (n + 3) 0)
          .flagpole .flag west
        · simp
          omega
        · decide

theorem ShapeReachable.initial : ShapeReachable initialShape :=
  Relation.ReflTransGen.refl

theorem ShapeReachable.valid {shape : Shape}
    (hreachable : ShapeReachable shape) : shape.Valid := by
  change Relation.ReflTransGen ShapeStep initialShape shape at hreachable
  induction hreachable with
  | refl => exact initialShape_valid
  | tail hprefix hstep ih =>
      rcases hstep with ⟨p, role, hnext⟩
      exact hnext.valid ih

theorem topOpen_reachable (n : ℕ) (bottom : Branch)
    (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨.start, bottom, tail⟩
      ⟨.open n, bottom, tail⟩ := by
  have hstem0 : Relation.ReflTransGen ShapeStep ⟨.start, bottom, tail⟩
      ⟨.stem0, bottom, tail⟩ :=
    Relation.ReflTransGen.refl.tail
      ⟨point 0 1, .topArm0, Next.topStem0 bottom tail⟩
  have hstem1 := hstem0.tail
    (show ShapeStep ⟨.stem0, bottom, tail⟩ ⟨.stem1, bottom, tail⟩ from
      ⟨point 0 2, .topArm1, Next.topStem1 bottom tail⟩)
  have hopen0 := hstem1.tail
    (show ShapeStep ⟨.stem1, bottom, tail⟩ ⟨.open 0, bottom, tail⟩ from
      ⟨point 0 3, .topArmTurn, Next.topOpen bottom tail⟩)
  induction n with
  | zero => exact hopen0
  | succ n ih =>
      exact ih.tail ⟨point (n + 1) 3, .topArmRepeat,
        Next.topRepeat n bottom tail⟩

theorem topBranch_reachable (top bottom : Branch) (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨.start, bottom, tail⟩
      ⟨top, bottom, tail⟩ := by
  cases top with
  | start => exact Relation.ReflTransGen.refl
  | stem0 =>
      exact Relation.ReflTransGen.refl.tail
        ⟨point 0 1, .topArm0, Next.topStem0 bottom tail⟩
  | stem1 =>
      exact (Relation.ReflTransGen.refl.tail
        (show ShapeStep ⟨.start, bottom, tail⟩ ⟨.stem0, bottom, tail⟩ from
          ⟨point 0 1, .topArm0, Next.topStem0 bottom tail⟩)).tail
        ⟨point 0 2, .topArm1, Next.topStem1 bottom tail⟩
  | «open» n => exact topOpen_reachable n bottom tail
  | turn n =>
      exact (topOpen_reachable n bottom tail).tail
        ⟨point (n + 1) 3, .topFingerTurn, Next.topTurn n bottom tail⟩
  | mid n =>
      exact ((topOpen_reachable n bottom tail).tail
        (show ShapeStep ⟨.open n, bottom, tail⟩ ⟨.turn n, bottom, tail⟩ from
          ⟨point (n + 1) 3, .topFingerTurn,
            Next.topTurn n bottom tail⟩)).tail
        ⟨point (n + 1) 2, .topFingerMid, Next.topMid n bottom tail⟩
  | tip n =>
      exact (((topOpen_reachable n bottom tail).tail
        (show ShapeStep ⟨.open n, bottom, tail⟩ ⟨.turn n, bottom, tail⟩ from
          ⟨point (n + 1) 3, .topFingerTurn,
            Next.topTurn n bottom tail⟩)).tail
        (show ShapeStep ⟨.turn n, bottom, tail⟩ ⟨.mid n, bottom, tail⟩ from
          ⟨point (n + 1) 2, .topFingerMid,
            Next.topMid n bottom tail⟩)).tail
        ⟨point (n + 1) 1, .topFingerTip, Next.topTip n bottom tail⟩

theorem bottomOpen_reachable (n : ℕ) (top : Branch)
    (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨top, .start, tail⟩
      ⟨top, .open n, tail⟩ := by
  have hstem0 : Relation.ReflTransGen ShapeStep ⟨top, .start, tail⟩
      ⟨top, .stem0, tail⟩ :=
    Relation.ReflTransGen.refl.tail
      ⟨point 0 (-1), .bottomArm0, Next.bottomStem0 top tail⟩
  have hstem1 := hstem0.tail
    (show ShapeStep ⟨top, .stem0, tail⟩ ⟨top, .stem1, tail⟩ from
      ⟨point 0 (-2), .bottomArm1, Next.bottomStem1 top tail⟩)
  have hopen0 := hstem1.tail
    (show ShapeStep ⟨top, .stem1, tail⟩ ⟨top, .open 0, tail⟩ from
      ⟨point 0 (-3), .bottomArmTurn, Next.bottomOpen top tail⟩)
  induction n with
  | zero => exact hopen0
  | succ n ih =>
      exact ih.tail ⟨point (n + 1) (-3), .bottomArmRepeat,
        Next.bottomRepeat n top tail⟩

theorem bottomBranch_reachable (top bottom : Branch)
    (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨top, .start, tail⟩
      ⟨top, bottom, tail⟩ := by
  cases bottom with
  | start => exact Relation.ReflTransGen.refl
  | stem0 =>
      exact Relation.ReflTransGen.refl.tail
        ⟨point 0 (-1), .bottomArm0, Next.bottomStem0 top tail⟩
  | stem1 =>
      exact (Relation.ReflTransGen.refl.tail
        (show ShapeStep ⟨top, .start, tail⟩ ⟨top, .stem0, tail⟩ from
          ⟨point 0 (-1), .bottomArm0, Next.bottomStem0 top tail⟩)).tail
        ⟨point 0 (-2), .bottomArm1, Next.bottomStem1 top tail⟩
  | «open» n => exact bottomOpen_reachable n top tail
  | turn n =>
      exact (bottomOpen_reachable n top tail).tail
        ⟨point (n + 1) (-3), .bottomFingerTurn, Next.bottomTurn n top tail⟩
  | mid n =>
      exact ((bottomOpen_reachable n top tail).tail
        (show ShapeStep ⟨top, .open n, tail⟩ ⟨top, .turn n, tail⟩ from
          ⟨point (n + 1) (-3), .bottomFingerTurn,
            Next.bottomTurn n top tail⟩)).tail
        ⟨point (n + 1) (-2), .bottomFingerMid, Next.bottomMid n top tail⟩
  | tip n =>
      exact (((bottomOpen_reachable n top tail).tail
        (show ShapeStep ⟨top, .open n, tail⟩ ⟨top, .turn n, tail⟩ from
          ⟨point (n + 1) (-3), .bottomFingerTurn,
            Next.bottomTurn n top tail⟩)).tail
        (show ShapeStep ⟨top, .turn n, tail⟩ ⟨top, .mid n, tail⟩ from
          ⟨point (n + 1) (-2), .bottomFingerMid,
            Next.bottomMid n top tail⟩)).tail
        ⟨point (n + 1) (-1), .bottomFingerTip, Next.bottomTip n top tail⟩

/-- The declarative cross-branch invariant is exact: it contains no
unreachable partial normal forms. -/
theorem Shape.Valid.reachable {shape : Shape} (hvalid : shape.Valid) :
    ShapeReachable shape := by
  rcases shape with ⟨top, bottom, tail⟩
  cases tail with
  | absent =>
      exact (topBranch_reachable top .start .absent).trans
        (bottomBranch_reachable top bottom .absent)
  | key n =>
      rcases hvalid with ⟨rfl, rfl⟩
      exact ((topBranch_reachable (.tip n) .start .absent).trans
        (bottomBranch_reachable (.tip n) (.tip n) .absent)).tail
          ⟨point (n + 1) 0, .keystone, Next.key n⟩
  | pole n =>
      rcases hvalid with ⟨rfl, rfl⟩
      have hkey := ((topBranch_reachable (.tip n) .start .absent).trans
        (bottomBranch_reachable (.tip n) (.tip n) .absent)).tail
          (show ShapeStep ⟨.tip n, .tip n, .absent⟩
              ⟨.tip n, .tip n, .key n⟩ from
            ⟨point (n + 1) 0, .keystone, Next.key n⟩)
      exact hkey.tail ⟨point (n + 2) 0, .flagpole, Next.pole n⟩
  | flag n =>
      rcases hvalid with ⟨rfl, rfl⟩
      have hkey := ((topBranch_reachable (.tip n) .start .absent).trans
        (bottomBranch_reachable (.tip n) (.tip n) .absent)).tail
          (show ShapeStep ⟨.tip n, .tip n, .absent⟩
              ⟨.tip n, .tip n, .key n⟩ from
            ⟨point (n + 1) 0, .keystone, Next.key n⟩)
      have hpole := hkey.tail
        (show ShapeStep ⟨.tip n, .tip n, .key n⟩
            ⟨.tip n, .tip n, .pole n⟩ from
          ⟨point (n + 2) 0, .flagpole, Next.pole n⟩)
      exact hpole.tail ⟨point (n + 3) 0, .flag, Next.flag n⟩

/-- One abstract transition has a genuine aTAM successor with precisely the
advertised target normal form. -/
theorem Next.exists_oneStep {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (current : system.State)
    (hcurrent : current.1 = shapeAssembly before) :
    ∃ nextState : system.State,
      system.OneStep current nextState ∧
        nextState.1 = shapeAssembly after := by
  let hattach := hnext.canAttach current hcurrent
  let nextState := system.attachState current p (tile role) hattach
  refine ⟨nextState, system.canAttach_oneStep current p (tile role) hattach, ?_⟩
  rw [system.attachState_val, hcurrent, ← hnext.shapeAssembly_place]

/-- Every reachable coordinate normal form is a legal finite production of
the exact Figure-4 system. -/
theorem ShapeReachable.exists_finiteProduction {shape : Shape}
    (hreachable : ShapeReachable shape) :
    ∃ state : system.State,
      system.FiniteProduces system.seedState state ∧
        state.1 = shapeAssembly shape := by
  change Relation.ReflTransGen ShapeStep initialShape shape at hreachable
  induction hreachable with
  | refl =>
      exact ⟨system.seedState, Relation.ReflTransGen.refl,
        initialShape_assembly.symm⟩
  | @tail middle finish hprefix hstep ih =>
      rcases ih with ⟨middleState, hproduces, hmiddle⟩
      rcases hstep with ⟨p, role, hnext⟩
      rcases hnext.exists_oneStep middleState hmiddle with
        ⟨finishState, hfinishStep, hfinish⟩
      exact ⟨finishState, hproduces.tail hfinishStep, hfinish⟩

end T18

end Witness

end Tile



end

-- source: Tile.Witness.T18.Frontier
section

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem pageDirections_univ :
    (Finset.univ : Finset (Geometry.Direction 2)) =
      {north, east, south, west} := by
  ext direction
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_iff]
  exact direction_eq_page_direction direction

theorem attachmentStrength_pageSum
    (assembly : RawAssembly 2 (GluePort Glue))
    (p : Geometry.Position 2) (candidate : TileType 2 (GluePort Glue)) :
    attachmentStrength gluePhysics.interactionLaw assembly p candidate =
      contribution gluePhysics.interactionLaw assembly p candidate north +
      contribution gluePhysics.interactionLaw assembly p candidate east +
      contribution gluePhysics.interactionLaw assembly p candidate south +
      contribution gluePhysics.interactionLaw assembly p candidate west := by
  unfold attachmentStrength
  rw [pageDirections_univ]
  rw [Finset.sum_insert (by decide : north ∉
    ({east, south, west} : Finset (Geometry.Direction 2)))]
  rw [Finset.sum_insert (by decide : east ∉
    ({south, west} : Finset (Geometry.Direction 2)))]
  rw [Finset.sum_insert (by decide : south ∉
    ({west} : Finset (Geometry.Direction 2)))]
  rw [Finset.sum_singleton]
  omega

theorem position_eq_point (p : Geometry.Position 2) :
    p = point (p 0) (p 1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

theorem contribution_eq_zero_of_blank
    (assembly : RawAssembly 2 (GluePort Glue))
    (p : Geometry.Position 2) (candidate : TileType 2 (GluePort Glue))
    (direction : Geometry.Direction 2) (hblank : candidate direction = none) :
    contribution gluePhysics.interactionLaw assembly p candidate direction = 0 := by
  unfold contribution
  split
  · rfl
  · rename_i neighbor hneighbor
    simp [bondStrength, hblank, GluePhysics.interactionLaw]

theorem contribution_eq_zero_or_strength
    (assembly : RawAssembly 2 (GluePort Glue))
    (p : Geometry.Position 2) (candidate : TileType 2 (GluePort Glue))
    (direction : Geometry.Direction 2) (label : Glue)
    (hface : candidate direction = some label) :
    contribution gluePhysics.interactionLaw assembly p candidate direction = 0 ∨
      contribution gluePhysics.interactionLaw assembly p candidate direction =
        strength label := by
  unfold contribution
  split
  · exact Or.inl rfl
  · rename_i neighbor hneighbor
    unfold bondStrength
    rw [hface]
    change gluePhysics.bond (some label) (neighbor direction.opposite) = 0 ∨
      gluePhysics.bond (some label) (neighbor direction.opposite) = strength label
    cases hport : neighbor direction.opposite with
    | none => simp [hport]
    | some other =>
        by_cases heq : label = other
        · subst other
          right
          exact gluePhysics.bond_same label
        · left
          simp [GluePhysics.bond, heq]

theorem contribution_eq_zero_or_faceStrength
    (assembly : RawAssembly 2 (GluePort Glue))
    (p : Geometry.Position 2) (candidate : TileType 2 (GluePort Glue))
    (direction : Geometry.Direction 2) :
    contribution gluePhysics.interactionLaw assembly p candidate direction = 0 ∨
      contribution gluePhysics.interactionLaw assembly p candidate direction =
        faceStrength (candidate direction) := by
  cases hface : candidate direction with
  | none =>
      left
      exact contribution_eq_zero_of_blank assembly p candidate direction hface
  | some label =>
      simpa [faceStrength] using
        contribution_eq_zero_or_strength assembly p candidate direction label hface

theorem contribution_eq_two_exposes_role
    (shape : Shape) (p : Geometry.Position 2) (candidate : Role)
    (direction : Geometry.Direction 2)
    (hstrength : contribution gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile candidate) direction = 2) :
    ∃ neighborRole,
      roleAt shape (Geometry.Position.translate direction.step p) =
          some neighborRole ∧
        bondStrength gluePhysics.interactionLaw
          (tile candidate) (tile neighborRole) direction = 2 := by
  unfold contribution at hstrength
  cases hrole : roleAt shape
      (Geometry.Position.translate direction.step p) with
  | none =>
      simp [shapeAssembly, hrole] at hstrength
  | some neighborRole =>
      refine ⟨neighborRole, rfl, ?_⟩
      simpa [shapeAssembly, hrole] using hstrength

theorem some_eq_two_of_zero_or_two {a b c d : ℕ}
    (hsum : 2 ≤ a + b + c + d)
    (ha : a = 0 ∨ a = 2) (hb : b = 0 ∨ b = 2)
    (hc : c = 0 ∨ c = 2) (hd : d = 0 ∨ d = 2) :
    a = 2 ∨ b = 2 ∨ c = 2 ∨ d = 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> omega

theorem zero_or_two_of_zero_or_eq {a face : ℕ}
    (hvalue : a = 0 ∨ a = face) (hface : face = 0 ∨ face = 2) :
    a = 0 ∨ a = 2 := by
  rcases hvalue with ha | ha
  · exact Or.inl ha
  · rcases hface with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr ha

/-- Every enabled non-keystone tile exposes at least one strength-two side.
The two weak labels cannot add to two on any other role: each such role has at
most one weak face. -/
theorem enabled_nonKeystone_has_strongSide (shape : Shape)
    (p : Geometry.Position 2) (role : Role) (hne : role ≠ .keystone)
    (henabled : EnabledAt 2 gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile role)) :
    ∃ direction, contribution gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile role) direction = 2 := by
  have hstrength := henabled.2
  rw [attachmentStrength_pageSum] at hstrength
  let a := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile role) north
  let b := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile role) east
  let c := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile role) south
  let d := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile role) west
  have hsum : 2 ≤ a + b + c + d := by
    simpa [a, b, c, d] using hstrength
  have hnorth := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile role) north
  have heast := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile role) east
  have hsouth := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile role) south
  have hwest := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile role) west
  cases role
  case keystone => exact (hne rfl).elim
  case topFingerTip =>
    have ha : a = 0 ∨ a = 2 := by
      simpa [a, faceStrength, tile, ports, Ports.at, strength, north] using
        hnorth
    have hb : b = 0 ∨ b = 0 := by
      simpa [b, faceStrength, tile, ports, Ports.at, strength, east] using
        heast
    have hc : c = 0 ∨ c = 1 := by
      simpa [c, faceStrength, tile, ports, Ports.at, strength, south] using
        hsouth
    have hd : d = 0 ∨ d = 0 := by
      simpa [d, faceStrength, tile, ports, Ports.at, strength, west] using
        hwest
    have haTwo : a = 2 := by omega
    exact ⟨north, haTwo⟩
  case bottomFingerTip =>
    have ha : a = 0 ∨ a = 1 := by
      simpa [a, faceStrength, tile, ports, Ports.at, strength, north] using
        hnorth
    have hb : b = 0 ∨ b = 0 := by
      simpa [b, faceStrength, tile, ports, Ports.at, strength, east] using
        heast
    have hc : c = 0 ∨ c = 2 := by
      simpa [c, faceStrength, tile, ports, Ports.at, strength, south] using
        hsouth
    have hd : d = 0 ∨ d = 0 := by
      simpa [d, faceStrength, tile, ports, Ports.at, strength, west] using
        hwest
    have hcTwo : c = 2 := by omega
    exact ⟨south, hcTwo⟩
  all_goals
    have ha : a = 0 ∨ a = 2 := by
      apply zero_or_two_of_zero_or_eq (by simpa [a] using hnorth)
      simp [faceStrength, tile, ports, Ports.at, strength, north]
    have hb : b = 0 ∨ b = 2 := by
      apply zero_or_two_of_zero_or_eq (by simpa [b] using heast)
      simp [faceStrength, tile, ports, Ports.at, strength, east]
    have hc : c = 0 ∨ c = 2 := by
      apply zero_or_two_of_zero_or_eq (by simpa [c] using hsouth)
      simp [faceStrength, tile, ports, Ports.at, strength, south]
    have hd : d = 0 ∨ d = 2 := by
      apply zero_or_two_of_zero_or_eq (by simpa [d] using hwest)
      simp [faceStrength, tile, ports, Ports.at, strength, west]
    rcases some_eq_two_of_zero_or_two hsum ha hb hc hd with
      haTwo | hbTwo | hcTwo | hdTwo
    · exact ⟨north, haTwo⟩
    · exact ⟨east, hbTwo⟩
    · exact ⟨south, hcTwo⟩
    · exact ⟨west, hdTwo⟩

/-- Prefix closure behind every declared strength-two input.  If a normalized
tile is present, the cell from which that role could have attached is also
occupied.  The payload at a repeat predecessor may be either the arm corner
or another repeat, so the conclusion intentionally existentially hides it. -/
theorem topOpen_west_occupied (n : ℕ) (bottom : Branch)
    (tail : TailStage) :
    ∃ predecessorRole, roleAt ⟨.open n, bottom, tail⟩ (point n 3) =
      some predecessorRole := by
  cases n with
  | zero =>
      exact ⟨.topArmTurn, by simp [roleAt, topValue, topArmValue]⟩
  | succ n =>
      refine ⟨.topArmRepeat, roleAt_eq_some_of_topValue ?_⟩
      simp [topValue, topArmValue]
      omega

theorem bottomOpen_west_occupied (n : ℕ) (top : Branch)
    (tail : TailStage) :
    ∃ predecessorRole, roleAt ⟨top, .open n, tail⟩ (point n (-3)) =
      some predecessorRole := by
  cases n with
  | zero =>
      exact ⟨.bottomArmTurn, roleAt_eq_some_of_bottomValue (by
        simp [bottomValue, bottomArmValue])⟩
  | succ n =>
      refine ⟨.bottomArmRepeat, roleAt_eq_some_of_bottomValue ?_⟩
      simp [bottomValue, bottomArmValue]
      omega

/-- The tile introduced by an advertised noncooperative event already sees
one occupied declared input. -/
theorem Next.strongInputOccupiedBefore {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) {direction : Geometry.Direction 2}
    (hinput : ∃ parent, StrongForward role direction parent) :
    ∃ predecessorRole,
      roleAt before (Geometry.Position.translate direction.step p) =
        some predecessorRole := by
  cases hnext
  case topRepeat n bottom tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      simpa using topOpen_west_occupied n bottom tail
  case topTurn n bottom tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      simpa using topOpen_west_occupied n bottom tail
  case bottomRepeat n top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      simpa using bottomOpen_west_occupied n top tail
  case bottomTurn n top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      simpa using bottomOpen_west_occupied n top tail
  case bottomStem1 top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = north := by aesop
      subst direction
      exact ⟨.bottomArm0, roleAt_eq_some_of_bottomValue (by
        simp [bottomValue])⟩
  case bottomOpen top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = north := by aesop
      subst direction
      exact ⟨.bottomArm1, roleAt_eq_some_of_bottomValue (by
        simp [bottomValue])⟩
  case bottomMid n top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = south := by aesop
      subst direction
      exact ⟨.bottomFingerTurn, roleAt_eq_some_of_bottomValue (by
        simp [bottomValue])⟩
  case bottomTip n top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = south := by aesop
      subst direction
      exact ⟨.bottomFingerMid, roleAt_eq_some_of_bottomValue (by
        simp [bottomValue])⟩
  case pole n =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      exact ⟨.keystone, roleAt_eq_some_of_tailValue (by
        simp [tailValue]
        omega)⟩
  case flag n =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      exact ⟨.flagpole, roleAt_eq_some_of_tailValue (by
        simp [tailValue]
        omega)⟩
  case key n => simp [StrongForward] at hinput
  all_goals
    simp [StrongForward] at hinput
    subst_vars
    simp [roleAt, topValue, bottomValue, tailValue, topArmValue,
      bottomArmValue, topValue_eq_none_of_nonpositive,
      bottomValue_eq_none_of_nonnegative]

theorem strongInputClosed_of_reachable {shape : Shape}
    (hreachable : ShapeReachable shape) {child parent : Role}
    {direction : Geometry.Direction 2} (hforward : StrongForward child direction parent)
    {q : Geometry.Position 2} (hchild : roleAt shape q = some child) :
    ∃ predecessorRole,
      roleAt shape (Geometry.Position.translate direction.step q) =
        some predecessorRole := by
  change Relation.ReflTransGen ShapeStep initialShape shape at hreachable
  induction hreachable with
  | refl =>
      rcases hforward with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h | h <;>
        rcases h with ⟨rfl, rfl, rfl⟩ <;>
        rw [position_eq_point q] at hchild <;>
        simp [initialShape, roleAt, topValue, bottomValue, tailValue] at hchild
  | @tail middle finish hprefix hstep ih =>
      rcases hstep with ⟨newPosition, newRole, hnext⟩
      have hsub : Configuration.IsSubconfiguration
          (roleAt middle) (roleAt finish) := by
        rw [hnext.roleAt_place]
        exact Configuration.isSubconfiguration_place
          hnext.roleAt_before_target_eq_none
      by_cases hq : q = newPosition
      · subst q
        have hnewRole : newRole = child := by
          rw [hnext.roleAt_place] at hchild
          simpa [Configuration.place] using hchild
        subst child
        rcases hnext.strongInputOccupiedBefore ⟨parent, hforward⟩ with
          ⟨predecessorRole, hpredecessor⟩
        exact ⟨predecessorRole, hsub _ _ hpredecessor⟩
      · have hchildBefore : roleAt middle q = some child := by
          rw [hnext.roleAt_place] at hchild
          simpa [Configuration.place, hq] using hchild
        rcases ih hchildBefore with
          ⟨predecessorRole, hpredecessor⟩
        exact ⟨predecessorRole, hsub _ _ hpredecessor⟩

theorem StrongForward.inputPrefixClosed {shape : Shape}
    {child parent : Role} {direction : Geometry.Direction 2}
    (hvalid : shape.Valid) (hforward : StrongForward child direction parent)
    {q : Geometry.Position 2} (hchild : roleAt shape q = some child) :
    ∃ predecessorRole,
      roleAt shape (Geometry.Position.translate direction.step q) =
        some predecessorRole :=
  strongInputClosed_of_reachable hvalid.reachable hforward hchild

theorem topStem0_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate south.step p) =
      some .seed) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .topArm0 after := by
  have hq := roleAt_eq_seed_iff.mp hparent
  have hp : p = point 0 1 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  rcases shape with ⟨top, bottom, tail⟩
  cases top
  case start =>
    exact ⟨⟨.stem0, bottom, tail⟩, Next.topStem0 bottom tail⟩
  all_goals simp only [topValue, topArmValue] at hfreeTop
  all_goals repeat' first | split at hfreeTop
  all_goals simp_all <;> omega

theorem topStem1_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate south.step p) =
      some .topArm0) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .topArm1 after := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  have hq := topArm0_position hparentTop
  have hp : p = point 0 2 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases top
  case stem0 =>
    exact ⟨⟨.stem1, bottom, tail⟩, Next.topStem1 bottom tail⟩
  all_goals simp only [topValue, topArmValue] at hparentTop hfreeTop
  all_goals repeat' first | split at hparentTop | split at hfreeTop
  all_goals simp_all <;> omega

theorem topOpen_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate south.step p) =
      some .topArm1) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .topArmTurn after := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  have hq := topArm1_position hparentTop
  have hp : p = point 0 3 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases top
  case stem1 =>
    exact ⟨⟨.open 0, bottom, tail⟩, Next.topOpen bottom tail⟩
  all_goals simp only [topValue, topArmValue] at hparentTop hfreeTop
  all_goals repeat' first | split at hparentTop | split at hfreeTop
  all_goals simp_all <;> omega

theorem topMid_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate north.step p) =
      some .topFingerTurn) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .topFingerMid after := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  rcases topFingerTurn_support hparentTop with ⟨n, hstage, hq⟩
  have hp : p = point (n + 1) 2 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hturn | hmid | htip
  · subst top
    exact ⟨⟨.mid n, bottom, tail⟩, Next.topMid n bottom tail⟩
  · subst top
    simp [topValue] at hfreeTop
  · subst top
    simp [topValue] at hfreeTop

theorem topTip_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate north.step p) =
      some .topFingerMid) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .topFingerTip after := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  rcases topFingerMid_support hparentTop with ⟨n, hstage, hq⟩
  have hp : p = point (n + 1) 1 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hmid | htip
  · subst top
    exact ⟨⟨.tip n, bottom, tail⟩, Next.topTip n bottom tail⟩
  · subst top
    simp [topValue] at hfreeTop

theorem topOpen_of_turnParent {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .topArmTurn) (hfree : roleAt shape p = none) :
    ∃ n, shape.top = .open n ∧ p = point (n + 1) 3 := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  have hq := topArmTurn_position hparentTop
  have hp : p = point 1 3 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases top
  case «open» n =>
    cases n with
    | zero => exact ⟨0, rfl, rfl⟩
    | succ n =>
        simp [topValue, topArmValue] at hfreeTop
  all_goals simp only [topValue, topArmValue] at hparentTop hfreeTop
  all_goals repeat' first | split at hparentTop | split at hfreeTop
  all_goals simp_all <;> omega

theorem topOpen_of_repeatParent {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .topArmRepeat) (hfree : roleAt shape p = none) :
    ∃ n, shape.top = .open n ∧ p = point (n + 1) 3 := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  rcases topArmRepeat_support hparentTop with
    ⟨n, hstage, hy, hlower, hupper⟩
  have hpY : p 1 = 3 := by
    rw [position_eq_point p] at hy
    simpa [Geometry.Position.translate] using hy
  have hpLower : 2 ≤ p 0 := by
    rw [position_eq_point p] at hlower
    simp [Geometry.Position.translate] at hlower
    omega
  have hpUpper : p 0 ≤ (n : ℤ) + 1 := by
    rw [position_eq_point p] at hupper
    simp [Geometry.Position.translate] at hupper
    omega
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hopen | hturn | hmid | htip
  · subst top
    have hpX : p 0 = (n : ℤ) + 1 := by
      by_contra hne
      have htarget : topValue (.open n) p = some .topArmRepeat := by
        rw [position_eq_point p]
        simp only [topValue, topArmValue]
        rw [if_neg (by simp; omega)]
        rw [if_neg (by simp; omega)]
        rw [if_neg (by simp; omega)]
        rw [if_pos (by simp; omega)]
      rw [htarget] at hfreeTop
      contradiction
    refine ⟨n, rfl, ?_⟩
    rw [position_eq_point p]
    apply point_eq_point.mpr
    omega
  · subst top
    rw [position_eq_point p] at hfreeTop
    simp only [topValue, topArmValue] at hfreeTop
    repeat' first | split at hfreeTop
    all_goals simp_all <;> omega
  · subst top
    rw [position_eq_point p] at hfreeTop
    simp only [topValue, topArmValue] at hfreeTop
    repeat' first | split at hfreeTop
    all_goals simp_all <;> omega
  · subst top
    rw [position_eq_point p] at hfreeTop
    simp only [topValue, topArmValue] at hfreeTop
    repeat' first | split at hfreeTop
    all_goals simp_all <;> omega

theorem bottomStem0_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate north.step p) =
      some .seed) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .bottomArm0 after := by
  have hq := roleAt_eq_seed_iff.mp hparent
  have hp : p = point 0 (-1) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  rcases shape with ⟨top, bottom, tail⟩
  cases bottom
  case start =>
    exact ⟨⟨top, .stem0, tail⟩, Next.bottomStem0 top tail⟩
  all_goals simp only [bottomValue, bottomArmValue] at hfreeBottom
  all_goals repeat' first | split at hfreeBottom
  all_goals simp_all <;> omega

theorem bottomStem1_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate north.step p) =
      some .bottomArm0) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .bottomArm1 after := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  have hq := bottomArm0_position hparentBottom
  have hp : p = point 0 (-2) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases bottom
  case stem0 =>
    exact ⟨⟨top, .stem1, tail⟩, Next.bottomStem1 top tail⟩
  all_goals simp only [bottomValue, bottomArmValue] at hparentBottom hfreeBottom
  all_goals repeat' first | split at hparentBottom | split at hfreeBottom
  all_goals simp_all <;> omega

theorem bottomOpen_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate north.step p) =
      some .bottomArm1) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .bottomArmTurn after := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  have hq := bottomArm1_position hparentBottom
  have hp : p = point 0 (-3) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases bottom
  case stem1 =>
    exact ⟨⟨top, .open 0, tail⟩, Next.bottomOpen top tail⟩
  all_goals simp only [bottomValue, bottomArmValue] at hparentBottom hfreeBottom
  all_goals repeat' first | split at hparentBottom | split at hfreeBottom
  all_goals simp_all <;> omega

theorem bottomMid_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate south.step p) =
      some .bottomFingerTurn) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .bottomFingerMid after := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  rcases bottomFingerTurn_support hparentBottom with ⟨n, hstage, hq⟩
  have hp : p = point (n + 1) (-2) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hturn | hmid | htip
  · subst bottom
    exact ⟨⟨top, .mid n, tail⟩, Next.bottomMid n top tail⟩
  · subst bottom
    simp [bottomValue] at hfreeBottom
  · subst bottom
    simp [bottomValue] at hfreeBottom

theorem bottomTip_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate south.step p) =
      some .bottomFingerMid) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .bottomFingerTip after := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  rcases bottomFingerMid_support hparentBottom with ⟨n, hstage, hq⟩
  have hp : p = point (n + 1) (-1) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hmid | htip
  · subst bottom
    exact ⟨⟨top, .tip n, tail⟩, Next.bottomTip n top tail⟩
  · subst bottom
    simp [bottomValue] at hfreeBottom

theorem bottomOpen_of_turnParent {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .bottomArmTurn) (hfree : roleAt shape p = none) :
    ∃ n, shape.bottom = .open n ∧ p = point (n + 1) (-3) := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  have hq := bottomArmTurn_position hparentBottom
  have hp : p = point 1 (-3) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases bottom
  case «open» n =>
    cases n with
    | zero => exact ⟨0, rfl, rfl⟩
    | succ n =>
        simp [bottomValue, bottomArmValue] at hfreeBottom
  all_goals simp only [bottomValue, bottomArmValue] at hparentBottom hfreeBottom
  all_goals repeat' first | split at hparentBottom | split at hfreeBottom
  all_goals simp_all <;> omega

theorem bottomOpen_of_repeatParent {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .bottomArmRepeat) (hfree : roleAt shape p = none) :
    ∃ n, shape.bottom = .open n ∧ p = point (n + 1) (-3) := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  rcases bottomArmRepeat_support hparentBottom with
    ⟨n, hstage, hy, hlower, hupper⟩
  have hpY : p 1 = -3 := by
    rw [position_eq_point p] at hy
    simpa [Geometry.Position.translate] using hy
  have hpLower : 2 ≤ p 0 := by
    rw [position_eq_point p] at hlower
    simp [Geometry.Position.translate] at hlower
    omega
  have hpUpper : p 0 ≤ (n : ℤ) + 1 := by
    rw [position_eq_point p] at hupper
    simp [Geometry.Position.translate] at hupper
    omega
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hopen | hturn | hmid | htip
  · subst bottom
    have hpX : p 0 = (n : ℤ) + 1 := by
      by_contra hne
      have htarget : bottomValue (.open n) p = some .bottomArmRepeat := by
        rw [position_eq_point p]
        simp only [bottomValue, bottomArmValue]
        rw [if_neg (by simp; omega)]
        rw [if_neg (by simp; omega)]
        rw [if_neg (by simp; omega)]
        rw [if_pos (by simp; omega)]
      rw [htarget] at hfreeBottom
      contradiction
    refine ⟨n, rfl, ?_⟩
    rw [position_eq_point p]
    apply point_eq_point.mpr
    omega
  · subst bottom
    rw [position_eq_point p] at hfreeBottom
    simp only [bottomValue, bottomArmValue] at hfreeBottom
    repeat' first | split at hfreeBottom
    all_goals simp_all <;> omega
  · subst bottom
    rw [position_eq_point p] at hfreeBottom
    simp only [bottomValue, bottomArmValue] at hfreeBottom
    repeat' first | split at hfreeBottom
    all_goals simp_all <;> omega
  · subst bottom
    rw [position_eq_point p] at hfreeBottom
    simp only [bottomValue, bottomArmValue] at hfreeBottom
    repeat' first | split at hfreeBottom
    all_goals simp_all <;> omega

theorem tailPole_vacant_frontier {shape : Shape}
    (hvalid : shape.Valid) {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .keystone) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .flagpole after := by
  have hparentTail := tailValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTail := tailValue_eq_none_of_roleAt_eq_none hfree
  rcases keystone_tailSupport hparentTail with ⟨n, hstage, hq⟩
  have hp : p = point (n + 2) 0 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hkey | hpole | hflag
  · subst tail
    simp [Shape.Valid] at hvalid
    rcases hvalid with ⟨htop, hbottom⟩
    subst top
    subst bottom
    exact ⟨⟨.tip n, .tip n, .pole n⟩, Next.pole n⟩
  · subst tail
    simp [tailValue] at hfreeTail
  · subst tail
    simp [tailValue] at hfreeTail

theorem tailFlag_vacant_frontier {shape : Shape}
    (hvalid : shape.Valid) {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .flagpole) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .flag after := by
  have hparentTail := tailValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTail := tailValue_eq_none_of_roleAt_eq_none hfree
  rcases flagpole_tailSupport hparentTail with ⟨n, hstage, hq⟩
  have hp : p = point (n + 3) 0 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hpole | hflag
  · subst tail
    simp [Shape.Valid] at hvalid
    rcases hvalid with ⟨htop, hbottom⟩
    subst top
    subst bottom
    exact ⟨⟨.tip n, .tip n, .flag n⟩, Next.flag n⟩
  · subst tail
    simp [tailValue] at hfreeTail

/-- A vacant cell seeing a strength-two parent on one of the declared input
faces is exactly an advertised normal-form frontier event. -/
theorem StrongForward.vacant_frontier {shape : Shape}
    {child parent : Role} {direction : Geometry.Direction 2}
    (hvalid : shape.Valid) (hforward : StrongForward child direction parent)
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate direction.step p) =
      some parent)
    (hfree : roleAt shape p = none) :
    ∃ after, Next shape p child after := by
  rcases hforward with h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact topStem0_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact topStem1_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact topOpen_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases topOpen_of_turnParent hparent hfree with ⟨n, htop, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at htop
    subst top
    subst p
    exact ⟨⟨.open (n + 1), bottom, tail⟩, Next.topRepeat n bottom tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases topOpen_of_repeatParent hparent hfree with ⟨n, htop, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at htop
    subst top
    subst p
    exact ⟨⟨.open (n + 1), bottom, tail⟩, Next.topRepeat n bottom tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases topOpen_of_turnParent hparent hfree with ⟨n, htop, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at htop
    subst top
    subst p
    exact ⟨⟨.turn n, bottom, tail⟩, Next.topTurn n bottom tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases topOpen_of_repeatParent hparent hfree with ⟨n, htop, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at htop
    subst top
    subst p
    exact ⟨⟨.turn n, bottom, tail⟩, Next.topTurn n bottom tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact topMid_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact topTip_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact bottomStem0_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact bottomStem1_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact bottomOpen_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases bottomOpen_of_turnParent hparent hfree with ⟨n, hbottom, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at hbottom
    subst bottom
    subst p
    exact ⟨⟨top, .open (n + 1), tail⟩, Next.bottomRepeat n top tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases bottomOpen_of_repeatParent hparent hfree with ⟨n, hbottom, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at hbottom
    subst bottom
    subst p
    exact ⟨⟨top, .open (n + 1), tail⟩, Next.bottomRepeat n top tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases bottomOpen_of_turnParent hparent hfree with ⟨n, hbottom, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at hbottom
    subst bottom
    subst p
    exact ⟨⟨top, .turn n, tail⟩, Next.bottomTurn n top tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases bottomOpen_of_repeatParent hparent hfree with ⟨n, hbottom, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at hbottom
    subst bottom
    subst p
    exact ⟨⟨top, .turn n, tail⟩, Next.bottomTurn n top tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact bottomMid_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact bottomTip_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact tailPole_vacant_frontier hvalid hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact tailFlag_vacant_frontier hvalid hparent hfree

theorem strongSide_implies_next {shape : Shape}
    (hvalid : shape.Valid) {p : Geometry.Position 2} {role : Role}
    (hfree : roleAt shape p = none) {direction : Geometry.Direction 2}
    (hstrength : contribution gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile role) direction = 2) :
    ∃ after, Next shape p role after := by
  rcases contribution_eq_two_exposes_role shape p role direction hstrength with
    ⟨neighbor, hneighbor, hbond⟩
  rcases (bondStrength_eq_two_iff_strongForward role neighbor direction).mp
      hbond with hforward | hreverse
  · exact hforward.vacant_frontier hvalid hneighbor hfree
  · rcases hreverse.inputPrefixClosed hvalid hneighbor with
      ⟨predecessor, hpredecessor⟩
    have hcancel : Geometry.Position.translate direction.opposite.step
        (Geometry.Position.translate direction.step p) = p := by
      rw [Geometry.Direction.step_opposite]
      exact Geometry.Position.translate_neg direction.step p
    rw [hcancel, hfree] at hpredecessor
    contradiction

theorem contribution_eq_one_exposes_role
    (shape : Shape) (p : Geometry.Position 2) (candidate : Role)
    (direction : Geometry.Direction 2)
    (hstrength : contribution gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile candidate) direction = 1) :
    ∃ neighborRole,
      roleAt shape (Geometry.Position.translate direction.step p) =
          some neighborRole ∧
        bondStrength gluePhysics.interactionLaw
          (tile candidate) (tile neighborRole) direction = 1 := by
  unfold contribution at hstrength
  cases hrole : roleAt shape
      (Geometry.Position.translate direction.step p) with
  | none =>
      simp [shapeAssembly, hrole] at hstrength
  | some neighborRole =>
      refine ⟨neighborRole, rfl, ?_⟩
      simpa [shapeAssembly, hrole] using hstrength

theorem keystone_north_match (neighbor : Role)
    (hbond : bondStrength gluePhysics.interactionLaw
      (tile .keystone) (tile neighbor) north = 1) :
    neighbor = .topFingerTip := by
  cases neighbor <;>
    first
    | rfl
    | exfalso
      revert hbond
      decide

theorem keystone_south_match (neighbor : Role)
    (hbond : bondStrength gluePhysics.interactionLaw
      (tile .keystone) (tile neighbor) south = 1) :
    neighbor = .bottomFingerTip := by
  cases neighbor <;>
    first
    | rfl
    | exfalso
      revert hbond
      decide

/-- A printed upper fingertip can only come from the upper-track tip phase,
at its unique coordinate.  This is the track-separation fact used by the
cooperative frontier proof. -/
theorem roleAt_eq_topFingerTip_iff {shape : Shape}
    {q : Geometry.Position 2} :
    roleAt shape q = some .topFingerTip ↔
      ∃ n, shape.top = .tip n ∧ q = point (n + 1) 1 := by
  constructor
  · intro hrole
    exact (topValue_eq_topFingerTip_iff shape.top q).mp
      (topValue_eq_some_of_roleAt (by rfl) hrole)
  · rintro ⟨n, hbranch, rfl⟩
    apply roleAt_eq_some_of_topValue
    exact (topValue_eq_topFingerTip_iff shape.top _).mpr
      ⟨n, hbranch, rfl⟩

/-- Lower-track counterpart of `roleAt_eq_topFingerTip_iff`. -/
theorem roleAt_eq_bottomFingerTip_iff {shape : Shape}
    {q : Geometry.Position 2} :
    roleAt shape q = some .bottomFingerTip ↔
      ∃ n, shape.bottom = .tip n ∧ q = point (n + 1) (-1) := by
  constructor
  · intro hrole
    exact (bottomValue_eq_bottomFingerTip_iff shape.bottom q).mp
      (bottomValue_eq_some_of_roleAt (by rfl) hrole)
  · rintro ⟨n, hbranch, rfl⟩
    apply roleAt_eq_some_of_bottomValue
    exact (bottomValue_eq_bottomFingerTip_iff shape.bottom _).mpr
      ⟨n, hbranch, rfl⟩

theorem weakKey_vacant_frontier {shape : Shape}
    (hvalid : shape.Valid) {p : Geometry.Position 2}
    (htop : roleAt shape (Geometry.Position.translate north.step p) =
      some .topFingerTip)
    (hbottom : roleAt shape (Geometry.Position.translate south.step p) =
      some .bottomFingerTip)
    (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .keystone after := by
  rcases (roleAt_eq_topFingerTip_iff.mp htop) with
    ⟨topRepeats, hshapeTop, htopPosition⟩
  rcases (roleAt_eq_bottomFingerTip_iff.mp hbottom) with
    ⟨bottomRepeats, hshapeBottom, hbottomPosition⟩
  rw [position_eq_point p] at htopPosition hbottomPosition
  simp at htopPosition hbottomPosition
  have hrepeats : topRepeats = bottomRepeats := by omega
  have hp : p = point (topRepeats + 1) 0 := by
    rw [position_eq_point p]
    apply point_eq_point.mpr
    omega
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hshapeTop hshapeBottom
  subst top
  subst bottom
  subst bottomRepeats
  subst p
  have hcolumn : (topRepeats : ℤ) + 1 ≠ 0 := by omega
  cases tail with
  | absent =>
      exact ⟨⟨.tip topRepeats, .tip topRepeats, .key topRepeats⟩,
        Next.key topRepeats⟩
  | key n =>
      simp [Shape.Valid] at hvalid
      rcases hvalid with ⟨rfl, _⟩
      have hoccupied :
          roleAt ⟨.tip topRepeats, .tip topRepeats, .key topRepeats⟩
            (point (topRepeats + 1) 0) = some .keystone :=
        roleAt_eq_some_of_tailValue (by simp [tailValue])
      rw [hoccupied] at hfree
      contradiction
  | pole n =>
      simp [Shape.Valid] at hvalid
      rcases hvalid with ⟨rfl, _⟩
      have hoccupied :
          roleAt ⟨.tip topRepeats, .tip topRepeats, .pole topRepeats⟩
            (point (topRepeats + 1) 0) = some .keystone :=
        roleAt_eq_some_of_tailValue (by simp [tailValue])
      rw [hoccupied] at hfree
      contradiction
  | flag n =>
      simp [Shape.Valid] at hvalid
      rcases hvalid with ⟨rfl, _⟩
      have hoccupied :
          roleAt ⟨.tip topRepeats, .tip topRepeats, .flag topRepeats⟩
            (point (topRepeats + 1) 0) = some .keystone :=
        roleAt_eq_some_of_tailValue (by simp [tailValue])
      rw [hoccupied] at hfree
      contradiction

theorem enabled_keystone_implies_next (shape : Shape)
    (hvalid : shape.Valid) (p : Geometry.Position 2)
    (henabled : EnabledAt 2 gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile .keystone)) :
    ∃ after, Next shape p .keystone after := by
  rcases henabled with ⟨hfreeAssembly, hstrength⟩
  have hfree : roleAt shape p = none := by
    unfold Configuration.Vacant shapeAssembly at hfreeAssembly
    cases hrole : roleAt shape p <;> simp [hrole] at hfreeAssembly ⊢
  rw [attachmentStrength_pageSum] at hstrength
  let a := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile .keystone) north
  let b := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile .keystone) east
  let c := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile .keystone) south
  let d := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile .keystone) west
  have hsum : 2 ≤ a + b + c + d := by
    simpa [a, b, c, d] using hstrength
  have hnorth := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile .keystone) north
  have heast := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile .keystone) east
  have hsouth := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile .keystone) south
  have hwest := contribution_eq_zero_of_blank
    (shapeAssembly shape) p (tile .keystone) west rfl
  have ha : a = 0 ∨ a = 1 := by
    simpa [a, faceStrength, tile, ports, Ports.at, strength, north] using hnorth
  have hb : b = 0 ∨ b = 2 := by
    simpa [b, faceStrength, tile, ports, Ports.at, strength, east] using heast
  have hc : c = 0 ∨ c = 1 := by
    simpa [c, faceStrength, tile, ports, Ports.at, strength, south] using hsouth
  have hd : d = 0 := by simpa [d] using hwest
  rcases hb with hbZero | hbTwo
  · have haOne : a = 1 := by
      omega
    have hcOne : c = 1 := by
      omega
    have hnorthOne : contribution gluePhysics.interactionLaw
        (shapeAssembly shape) p (tile .keystone) north = 1 := by
      simpa [a] using haOne
    have hsouthOne : contribution gluePhysics.interactionLaw
        (shapeAssembly shape) p (tile .keystone) south = 1 := by
      simpa [c] using hcOne
    rcases contribution_eq_one_exposes_role shape p .keystone north
        hnorthOne with ⟨topNeighbor, htop, htopBond⟩
    rcases contribution_eq_one_exposes_role shape p .keystone south
        hsouthOne with ⟨bottomNeighbor, hbottom, hbottomBond⟩
    have htopRole : topNeighbor = .topFingerTip :=
      keystone_north_match topNeighbor htopBond
    have hbottomRole : bottomNeighbor = .bottomFingerTip :=
      keystone_south_match bottomNeighbor hbottomBond
    subst topNeighbor
    subst bottomNeighbor
    exact weakKey_vacant_frontier hvalid htop hbottom hfree
  · have heastTwo : contribution gluePhysics.interactionLaw
        (shapeAssembly shape) p (tile .keystone) east = 2 := by
      simpa [b] using hbTwo
    exact strongSide_implies_next hvalid hfree heastTwo

theorem vacant_roleAt_of_enabled {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (henabled : EnabledAt 2 gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile role)) : roleAt shape p = none := by
  have hfree := henabled.1
  unfold Configuration.Vacant shapeAssembly at hfree
  cases hrole : roleAt shape p <;> simp [hrole] at hfree ⊢

/-- Exact semantic frontier of every valid Figure-4 normal form. -/
theorem enabledAt_iff_exists_next (shape : Shape) (hvalid : shape.Valid)
    (p : Geometry.Position 2) (role : Role) :
    EnabledAt 2 gluePhysics.interactionLaw (shapeAssembly shape) p (tile role) ↔
      ∃ after, Next shape p role after := by
  constructor
  · intro henabled
    by_cases hkey : role = .keystone
    · subst role
      exact enabled_keystone_implies_next shape hvalid p henabled
    · rcases enabled_nonKeystone_has_strongSide shape p role hkey henabled with
        ⟨direction, hstrength⟩
      exact strongSide_implies_next hvalid
        (vacant_roleAt_of_enabled henabled) hstrength
  · rintro ⟨after, hnext⟩
    rcases hvalid.reachable.exists_finiteProduction with
      ⟨current, _, hcurrent⟩
    have hattach := hnext.canAttach current hcurrent
    simpa [system, hcurrent] using hattach.2

theorem mem_tileSet_iff_exists_role
    (candidate : TileType 2 (GluePort Glue)) :
    candidate ∈ tileSet ↔ ∃ role, tile role = candidate := by
  simp [tileSet]

/-- Inventory membership plus the exact enabled frontier, stated at the
paper-facing `CanAttach` layer. -/
theorem canAttach_iff_exists_next (shape : Shape) (hvalid : shape.Valid)
    (current : system.State) (hcurrent : current.1 = shapeAssembly shape)
    (p : Geometry.Position 2) (candidate : TileType 2 (GluePort Glue)) :
    system.CanAttach current p candidate ↔
      ∃ role after, candidate = tile role ∧ Next shape p role after := by
  constructor
  · rintro ⟨hinventory, henabled⟩
    rcases (mem_tileSet_iff_exists_role candidate).mp hinventory with
      ⟨role, hrole⟩
    subst candidate
    have henabledShape : EnabledAt 2 gluePhysics.interactionLaw
        (shapeAssembly shape) p (tile role) := by
      simpa [system, hcurrent] using henabled
    rcases (enabledAt_iff_exists_next shape hvalid p role).mp
        henabledShape with ⟨after, hnext⟩
    exact ⟨role, after, rfl, hnext⟩
  · rintro ⟨role, after, rfl, hnext⟩
    exact hnext.canAttach current hcurrent

/-- Sound normal form: every finite production from the Figure-4 seed is one
of the reachable coordinate shapes. -/
theorem FiniteProduces.exists_reachableShape_proof {state : system.State}
    (hproduces : system.FiniteProduces system.seedState state) :
    ∃ shape, ShapeReachable shape ∧ state.1 = shapeAssembly shape := by
  change Relation.ReflTransGen system.OneStep system.seedState state at hproduces
  induction hproduces with
  | refl =>
      exact ⟨initialShape, ShapeReachable.initial, initialShape_assembly.symm⟩
  | @tail middle finish hprefix hstep ih =>
      rcases ih with ⟨shape, hreachable, hmiddle⟩
      rcases (system.oneStep_iff_exists_canAttach middle finish).mp hstep with
        ⟨p, candidate, hattach, rfl⟩
      rcases (canAttach_iff_exists_next shape hreachable.valid middle hmiddle
          p candidate).mp hattach with
        ⟨role, afterShape, hcandidate, hnext⟩
      subst candidate
      refine ⟨afterShape,
        hreachable.tail ⟨p, role, hnext⟩, ?_⟩
      rw [system.attachState_val, hmiddle, ← hnext.shapeAssembly_place]

end T18

end Witness

end Tile



end

section
open Tile in
open Tile.Witness in
open Tile.Witness.T18 in
open Tile.ATAM in
theorem solution :
    ∀ {state : system.State}
    (hproduces : system.FiniteProduces system.seedState state),
    ∃ shape, ShapeReachable shape ∧ state.1 = shapeAssembly shape :=
  @Tile.Witness.T18.FiniteProduces.exists_reachableShape_proof
end

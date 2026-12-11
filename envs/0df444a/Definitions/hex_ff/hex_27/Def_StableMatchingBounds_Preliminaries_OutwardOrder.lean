-- Prove2me | Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
-- name    : StableMatchingBounds_Preliminaries_OutwardOrder
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:00:33.952399+00:00
-- url     : https://prove2.me/theorems/ff27c962-9bee-50f2-af3f-678bb39d916a
-- title:
--   The forward and backward outward rotation orders
-- statement:
--   Defines outward directions, with forward rotations outside the current downset and backward rotations inside it. The forward order inherits rotation precedence and the backward order reverses it. The bundle supplies the partial order, finiteness, and the underlying-rotation map.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Preliminaries/OutwardOrder.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Preliminaries/OutwardOrder.lean#L8-L11, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Preliminaries/OutwardOrder.lean#L14-L17, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Preliminaries/OutwardOrder.lean#L20-L23, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Preliminaries/OutwardOrder.lean#L26-L30
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- 回転を除去する前進方向と、除去を取り消す後退方向。 -/
inductive OutwardDirection where
  | forward
  | backward

/-- `D` の外側の回転に、元の回転順序を入れた型。 -/
abbrev ForwardRotation {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) :=
  {ρ : Rotation smp // ρ ∉ D}

/-- `D` の内側の回転に、元の回転順序の逆順を入れた型。 -/
abbrev BackwardRotation {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) :=
  OrderDual {ρ : Rotation smp // ρ ∈ D}

/-- 下方閉集合 `D` から指定した方向に進むときの回転の型。 -/
def OutwardRotation {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) : OutwardDirection → Type
  | .forward => ForwardRotation D
  | .backward => BackwardRotation D

/-- 指定した方向の外向き順序を引き継ぐ。 -/
noncomputable instance outwardRotationPartialOrder {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    PartialOrder (OutwardRotation D dir) := by
  cases dir
  · exact inferInstanceAs (PartialOrder (ForwardRotation D))
  · exact inferInstanceAs (PartialOrder (BackwardRotation D))

/-- 指定方向にある外向き回転は有限個である。 -/
instance OutwardRotation.finite {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Finite (OutwardRotation D dir) := by
  cases dir
  · exact inferInstanceAs (Finite (ForwardRotation D))
  · exact inferInstanceAs (Finite (BackwardRotation D))

/-- 外向き順序の元から、元の回転を取り出す。 -/
def OutwardRotation.toRotation {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (ρ : OutwardRotation D dir) : Rotation smp := by
  cases dir
  · exact (show ForwardRotation D from ρ).val
  · exact (OrderDual.ofDual (show BackwardRotation D from ρ)).val

/-- 前進順序での比較は、元の回転順序での比較と一致する。 -/
theorem OutwardRotation.forward_le_iff {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} (ρ σ : OutwardRotation D .forward) :
    ρ ≤ σ ↔ ρ.toRotation ≤ σ.toRotation :=
  Iff.rfl

/-- 後退順序での比較は、元の回転順序での逆向きの比較と一致する。 -/
theorem OutwardRotation.backward_le_iff {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} (ρ σ : OutwardRotation D .backward) :
    ρ ≤ σ ↔ σ.toRotation ≤ ρ.toRotation :=
  Iff.rfl

theorem OutwardRotation.le_iff {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} (ρ σ : OutwardRotation D dir) :
    ρ ≤ σ ↔
      match dir with
      | .forward => ρ.toRotation ≤ σ.toRotation
      | .backward => σ.toRotation ≤ ρ.toRotation := by
  cases dir <;> simp [OutwardRotation.forward_le_iff, OutwardRotation.backward_le_iff]

end StableMatchingBounds



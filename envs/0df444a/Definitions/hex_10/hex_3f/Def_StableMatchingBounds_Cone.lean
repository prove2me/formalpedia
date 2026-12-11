-- Prove2me | Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
-- name    : StableMatchingBounds_Cone
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:01:06.812905+00:00
-- url     : https://prove2.me/theorems/103fb429-b05e-5807-9103-aa867f51dd4d
-- title:
--   Outward cones, their supports, and target downsets
-- statement:
--   Defines Cone as a lower set of outward rotations, support as the men participating in at least one member rotation, and targetLowerSet as the downset after the corresponding outward changes. support_mono gives inclusion of supports. The definition works in both addition and reverse directions.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone.lean#L8-L11, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone.lean#L14-L17, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone.lean#L20-L24, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone.lean#L26-L29
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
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

/-- `D` から指定した方向への cone。 -/
abbrev Cone {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :=
  LowerSet (OutwardRotation D dir)

/-- cone `K` に含まれる回転のいずれかに参加する男性全体。 -/
def Cone.support {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} (K : Cone D dir) : Set smp.Man :=
  {m | ∃ ρ ∈ K, ρ.toRotation.ContainsMan m}

/-- cone の包含に沿って support も包含される。 -/
theorem Cone.support_mono {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} {K L : Cone D dir} (h : K ≤ L) :
    K.support ⊆ L.support :=
  fun _ ⟨ρ, hρ, hm⟩ => ⟨ρ, h hρ, hm⟩

/-- cone `K` に含まれる回転を元の回転集合の部分集合として取り出す。 -/
def Cone.toRotationSet {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} (K : Cone D dir) : Set (Rotation smp) :=
  OutwardRotation.toRotation '' (K : Set (OutwardRotation D dir))

/-- `K` を指定の方向に実行した後の下方閉集合。 -/
noncomputable def Cone.targetLowerSet {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (K : Cone D dir) : LowerSet (Rotation smp) := by
  cases dir with
  | forward =>
    refine ⟨(D : Set (Rotation smp)) ∪ K.toRotationSet, ?_⟩
    intro σ ρ hLe hσ
    rcases hσ with hσD | ⟨τ, hτ, rfl⟩
    · exact Or.inl (D.lower hLe hσD)
    · by_cases hρD : ρ ∈ D
      · exact Or.inl hρD
      · let ρ' : OutwardRotation D .forward := (⟨ρ, hρD⟩ : ForwardRotation D)
        have hρτ : ρ' ≤ τ := (OutwardRotation.forward_le_iff ρ' τ).mpr hLe
        exact Or.inr ⟨ρ', K.lower hρτ hτ, rfl⟩
  | backward =>
    refine ⟨(D : Set (Rotation smp)) \ K.toRotationSet, ?_⟩
    intro σ ρ hLe hσ
    refine ⟨D.lower hLe hσ.1, ?_⟩
    rintro ⟨τ, hτ, hEq⟩
    let σ' : OutwardRotation D .backward :=
      OrderDual.toDual (⟨σ, hσ.1⟩ : {x : Rotation smp // x ∈ D})
    have hστ : σ' ≤ τ := (OutwardRotation.backward_le_iff σ' τ).mpr (by
      change τ.toRotation ≤ σ
      simpa only [hEq] using hLe)
    exact hσ.2 ⟨σ', K.lower hστ hτ, rfl⟩

end StableMatchingBounds



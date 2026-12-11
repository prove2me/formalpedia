-- Prove2me | Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
-- name    : StableMatching_Rotation_Birkhoff
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:59:31.927267+00:00
-- url     : https://prove2.me/theorems/752a6d28-f91c-5759-a284-adcdc1ed2d1a
-- title:
--   Birkhoff correspondence between stable matchings and rotation downsets
-- statement:
--   Provides stableMatchingOrderIsoLowerSet, the finite distributive-lattice order isomorphism transported from join-irreducibles to rotations. Exposes toRotationLowerSet and ofRotationLowerSet with both inverse equations, lowerSetFintype, and the single-rotation insert characterization. This supplies the representation in Theorem 2.10(iii).
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Birkhoff.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Birkhoff.lean#L8-L13, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Birkhoff.lean#L26-L28, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Birkhoff.lean#L30-L32, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Birkhoff.lean#L34-L38, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Birkhoff.lean#L40-L44, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Birkhoff.lean#L58-L73
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Theorem 2.10 (corresponding result or component), PDF page 11, https://arxiv.org/pdf/2611.06604v1#page=11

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
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

/-- 安定マッチングと回転の下方閉集合の間の順序同型。 -/
noncomputable def stableMatchingOrderIsoLowerSet {smp : SMP n} :
    StableMatching smp ≃o LowerSet (Rotation smp) := by
  classical
  exact (OrderIso.lowerSetSupIrred (α := StableMatching smp)).trans
    (LowerSet.map (orderIsoSupIrred (smp := smp)).symm)

/-- 回転の下方閉集合全体を有限和や濃度の計算で扱うためのインスタンス。 -/
noncomputable instance lowerSetFintype {smp : SMP n} :
    Fintype (LowerSet (Rotation smp)) :=
  Fintype.ofFinite _

end Rotation

namespace StableMatching

variable {smp : SMP n}

/-- 安定マッチングに対応する回転の下方閉集合。 -/
noncomputable def toRotationLowerSet (M : StableMatching smp) : LowerSet (Rotation smp) :=
  Rotation.stableMatchingOrderIsoLowerSet M

/-- 回転の下方閉集合に対応する安定マッチング。 -/
noncomputable def ofRotationLowerSet (D : LowerSet (Rotation smp)) : StableMatching smp :=
  (Rotation.stableMatchingOrderIsoLowerSet (smp := smp)).symm D

/-- 安定マッチングを下方閉集合に写して戻すと、元の安定マッチングになる。 -/
@[simp]
theorem ofRotationLowerSet_toRotationLowerSet (M : StableMatching smp) :
    ofRotationLowerSet M.toRotationLowerSet = M :=
  Rotation.stableMatchingOrderIsoLowerSet.symm_apply_apply M

/-- 下方閉集合を安定マッチングに写して戻すと、元の下方閉集合になる。 -/
@[simp]
theorem toRotationLowerSet_ofRotationLowerSet (D : LowerSet (Rotation smp)) :
    (ofRotationLowerSet D).toRotationLowerSet = D :=
  Rotation.stableMatchingOrderIsoLowerSet.apply_symm_apply D

/-- 回転が下方閉集合に属するのは、対応する `SupIrred` 元が安定マッチング以下のとき。 -/
theorem mem_toRotationLowerSet_iff (M : StableMatching smp) (ρ : Rotation smp) :
    ρ ∈ M.toRotationLowerSet ↔ (Rotation.toSupIrred ρ).1 ≤ M := by
  classical
  change ρ ∈ LowerSet.map (Rotation.orderIsoSupIrred (smp := smp)).symm
    (OrderIso.lowerSetSupIrred M) ↔ (Rotation.toSupIrred ρ).1 ≤ M
  exact LowerSet.mem_map

end StableMatching

namespace Rotation

/-- 被覆辺の終点と始点に対応する下方閉集合の差は、その辺の回転のみからなる。 -/
theorem SMEdge.toRotationLowerSet_target_diff_source {smp : SMP n} (e : SMEdge smp) :
    (e.target.toRotationLowerSet : Set (Rotation smp)) \
      (e.source.toRotationLowerSet : Set (Rotation smp)) = {e.toRotation} := by
  apply Set.ext
  intro ρ
  change (ρ ∈ e.target.toRotationLowerSet ∧ ρ ∉ e.source.toRotationLowerSet) ↔
    ρ = e.toRotation
  simp only [StableMatching.mem_toRotationLowerSet_iff]
  constructor
  · rintro ⟨hTarget, hSource⟩
    apply toSupIrred_injective
    apply Subtype.ext
    exact e.existsUnique_supIrred.unique ⟨(toSupIrred ρ).2, hTarget, hSource⟩ e.supIrred_spec
  · rintro rfl
    exact e.supIrred_spec.2

/-- 回転を1つ加えた下方閉集合への遷移を表す被覆辺が存在する。 -/
theorem SMEdge.exists_of_lowerSet_insert {smp : SMP n}
    (D D' : LowerSet (Rotation smp)) (ρ : Rotation smp)
    (hρ : ρ ∉ D) (hInsert : (D' : Set (Rotation smp)) = insert ρ (D : Set (Rotation smp))) :
    ∃ e : SMEdge smp,
      e.source = StableMatching.ofRotationLowerSet D ∧
      e.target = StableMatching.ofRotationLowerSet D' ∧ e.toRotation = ρ := by
  have hSetCover : (D : Set (Rotation smp)) ⋖ (D' : Set (Rotation smp)) := by
    rw [hInsert]
    exact Set.covBy_insert hρ
  have hCover : D ⋖ D' := by
    refine ⟨hSetCover.lt, ?_⟩
    intro C hDC hCD'
    exact hSetCover.2 (c := (C : Set (Rotation smp))) hDC hCD'
  let e : SMEdge smp :=
    { source := StableMatching.ofRotationLowerSet D
      target := StableMatching.ofRotationLowerSet D'
      covBy := (apply_covBy_apply_iff (stableMatchingOrderIsoLowerSet (smp := smp)).symm).mpr hCover }
  refine ⟨e, rfl, rfl, ?_⟩
  apply Set.singleton_injective
  calc
    ({e.toRotation} : Set (Rotation smp)) = (D' : Set (Rotation smp)) \ (D : Set (Rotation smp)) := by
      simpa only [e, StableMatching.toRotationLowerSet_ofRotationLowerSet] using
        e.toRotationLowerSet_target_diff_source.symm
    _ = {ρ} := by rw [hInsert, Set.insert_sdiff_eq_singleton hρ]

end Rotation

end SMP

end StableMatching



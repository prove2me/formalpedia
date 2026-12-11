-- Prove2me | Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
-- name    : StableMatching_Rotation_Order
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:58:55.719551+00:00
-- url     : https://prove2.me/theorems/902e8fd3-06bf-5f84-836b-7e45ceb7d905
-- title:
--   Rotation precedence and chains for individual men
-- statement:
--   Transports the join-irreducible order to Rotation and gives orderIsoSupIrred. Defines manChain and proves comparability for two rotations containing the same man. The chain property supports sorted chain lists, boundary coordinates and the strict precedence theorem.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Order.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Order.lean#L19-L39, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Order.lean#L7-L11, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Order.lean#L13-L17, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Order.lean#L41-L43
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Theorem 2.11 (corresponding result or component), PDF page 11, https://arxiv.org/pdf/2611.06604v1#page=11

import Mathlib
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

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

/-- `SupIrred` 元の順序を回転に移した半順序。 -/
noncomputable instance rotationPartialOrder {smp : SMP n} :
    PartialOrder (Rotation smp) :=
  PartialOrder.lift (equivSupIrred (smp := smp))
    (equivSupIrred (smp := smp)).injective

/-- 回転と安定マッチングの `SupIrred` 元の間の順序同型。 -/
noncomputable def orderIsoSupIrred {smp : SMP n} :
    Rotation smp ≃o {j : StableMatching smp // SupIrred j} where
  toEquiv := equivSupIrred (smp := smp)
  map_rel_iff' := Iff.rfl

/-- 同じ男性が参加する二つの回転は比較可能である。 -/
theorem le_total_of_containsMan {smp : SMP n}
    {ρ₁ ρ₂ : Rotation smp} (m : smp.Man)
    (h₁ : ρ₁.ContainsMan m) (h₂ : ρ₂.ContainsMan m) :
    ρ₁ ≤ ρ₂ ∨ ρ₂ ≤ ρ₁ := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  have threshold_le_of_prefersOrEqual {w w' : smp.Woman} (hPref : w ≼[m] w') :
      Lattice.partnerThreshold m w ≤ Lattice.partnerThreshold m w' := by
    unfold Lattice.partnerThreshold
    apply Finset.inf_mono
    intro P hP
    rw [Finset.mem_filter] at hP ⊢
    exact ⟨hP.1, lt_of_le_of_lt hPref hP.2⟩
  change (toSupIrred ρ₁).1 ≤ (toSupIrred ρ₂).1 ∨ (toSupIrred ρ₂).1 ≤ (toSupIrred ρ₁).1
  rw [toSupIrred_val_eq_partnerThreshold hw₁, toSupIrred_val_eq_partnerThreshold hw₂]
  by_cases hPref : w₁ ≼[m] w₂
  · exact Or.inl (threshold_le_of_prefersOrEqual hPref)
  · have hReverse : w₂ ≺[m] w₁ :=
      (m.prefers_iff_not_prefersOrEqual w₂ w₁).mpr hPref
    exact Or.inr (threshold_le_of_prefersOrEqual (le_of_lt hReverse))

/-- 男性 `m` が参加する回転の集合。 -/
def manChain {smp : SMP n} (m : smp.Man) : Set (Rotation smp) :=
  {ρ | ρ.ContainsMan m}

/-- 回転が `m`-chain に属することと、男性 `m` がその回転に参加することは同値。 -/
@[simp]
theorem mem_manChain_iff {smp : SMP n} {ρ : Rotation smp} (m : smp.Man) :
    ρ ∈ manChain m ↔ ρ.ContainsMan m :=
  Iff.rfl

end Rotation

end SMP

end StableMatching



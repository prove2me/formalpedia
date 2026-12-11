-- Prove2me | Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
-- name    : StableMatching_Lattice_PartnerThreshold
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:53:39.068316+00:00
-- url     : https://prove2.me/theorems/f4e6e1a3-b702-521c-b566-36e96969c339
-- title:
--   Partner thresholds and join-irreducible matchings
-- statement:
--   Defines partnerThreshold for a man and a woman as the meet of the stable matchings giving him a strictly worse partner. If such matchings exist, the threshold is their least element. If the named woman is also his partner in some stable matching, the threshold is join-irreducible. Rotation edges use this to identify their join-irreducible matching.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/PartnerThreshold.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/PartnerThreshold.lean#L10-L12, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/PartnerThreshold.lean#L14-L36, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/PartnerThreshold.lean#L38-L49, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/PartnerThreshold.lean#L51-L72
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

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

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Lattice

variable {smp : SMP n}

/-- `m` の相手が `w` より悪い安定マッチング全体の meet。 -/
noncomputable def partnerThreshold (m : smp.Man) (w : smp.Woman) : StableMatching smp :=
  ((Finset.univ: Finset (StableMatching smp)).filter fun P => w ≺[m] (P.matching.partnerOfMan m)).inf id

/-- `m` の相手が `w` より悪い安定マッチングが存在するなら、境界元はそれらの最小元。 -/
theorem isLeast_partnerThreshold
    (m : smp.Man) (w : smp.Woman)
    (hWorse : ∃ P : StableMatching smp, w ≺[m] P.matching.partnerOfMan m) :
    IsLeast {P : StableMatching smp | w ≺[m] P.matching.partnerOfMan m}
      (partnerThreshold m w) := by
  unfold partnerThreshold
  constructor
  · refine Finset.inf_mem {P : StableMatching smp | w ≺[m] P.matching.partnerOfMan m}
      ?_ ?_ _ id ?_
    · obtain ⟨P, hP⟩ := hWorse
      exact lt_of_lt_of_le hP ((top_is_women_optimal P) m)
    · intro P hP Q hQ
      change w ≺[m] (P ⊓ Q).matching.partnerOfMan m
      rw [inf_partnerOfMan, menBetterPartner]
      split
      · exact hP
      · exact hQ
    · intro P hP
      exact (Finset.mem_filter.mp hP).2
  · intro P hP
    apply Finset.inf_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩

/-- より悪い安定相手が存在するなら、境界元以上であることと `m` の相手が `w` より悪いことは同値。 -/
theorem partnerThreshold_le_iff
    (m : smp.Man) (w : smp.Woman)
    (hWorse : ∃ P : StableMatching smp, w ≺[m] P.matching.partnerOfMan m)
    (P : StableMatching smp) :
    partnerThreshold m w ≤ P ↔ w ≺[m] P.matching.partnerOfMan m := by
  have hLeast := isLeast_partnerThreshold m w hWorse
  constructor
  · intro h
    exact lt_of_lt_of_le hLeast.1 (h m)
  · intro h
    exact hLeast.2 h

/-- `w` が `m` の安定相手で、さらに悪い安定相手も存在するなら、境界元は `SupIrred`。 -/
theorem supIrred_partnerThreshold
    (m : smp.Man) (w : smp.Woman)
    (hStable : ∃ P : StableMatching smp, P.matching.partnerOfMan m = w)
    (hWorse : ∃ P : StableMatching smp, w ≺[m] P.matching.partnerOfMan m) :
    SupIrred (partnerThreshold m w) := by
  have hLeast := isLeast_partnerThreshold m w hWorse
  constructor
  · rw [isMin_iff_eq_bot]
    intro hBot
    obtain ⟨R, hR⟩ := hStable
    have h := (bot_is_men_optimal R) m
    rw [hR, ← hBot] at h
    exact (m.prefersOrEqual_iff_not_prefers _ _).mp h hLeast.1
  · intro P Q hSup
    have h : w ≺[m] (P ⊔ Q).matching.partnerOfMan m := by
      rw [hSup]
      exact hLeast.1
    rw [sup_partnerOfMan, menWorsePartner] at h
    split at h
    · exact Or.inr (le_antisymm (le_sup_right.trans_eq hSup) (hLeast.2 h))
    · exact Or.inl (le_antisymm (le_sup_left.trans_eq hSup) (hLeast.2 h))

end Lattice

end SMP

end StableMatching



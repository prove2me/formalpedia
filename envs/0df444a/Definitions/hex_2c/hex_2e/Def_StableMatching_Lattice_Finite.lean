-- Prove2me | Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
-- name    : StableMatching_Lattice_Finite
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:52:34.556028+00:00
-- url     : https://prove2.me/theorems/2c2e9a7c-7ba9-584e-997e-f14783ec07ec
-- title:
--   The extremes of the stable matching lattice
-- statement:
--   Provides nonemptiness and the bounded order. The bottom stable matching is men-optimal and the top is women-optimal under the formal order. These extremes use the existence result from Gale–Shapley.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Finite.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Finite.lean#L8-L11, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Finite.lean#L13-L16, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Finite.lean#L18-L21, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Finite.lean#L23-L26
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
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
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Lattice

noncomputable instance stableMatchingNonempty
    {smp : SMP n} :
    Nonempty (StableMatching smp) :=
  GSState.exists_stable_matching smp

noncomputable instance stableMatchingBoundedOrder
    {smp : SMP n} :
    BoundedOrder (StableMatching smp) :=
  Fintype.toBoundedOrder (StableMatching smp)

theorem bot_is_men_optimal
    (M : StableMatching smp) :
    (⊥ : StableMatching smp) ≤ M :=
  bot_le

theorem top_is_women_optimal
    (M : StableMatching smp) :
    M ≤ (⊤ : StableMatching smp) :=
  le_top

end Lattice

end SMP

end StableMatching



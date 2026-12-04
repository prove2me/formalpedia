-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN.gk_cast
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:21:18.647086+00:00
-- url     : https://prove2.me/submissions/e280abb8-59ca-4ebc-8e39-b02a6cb8bf4e

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7}
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
variable (X : RunN D)
theorem solution : ((X.Tq * X.Q - 2 : ℕ) : ℝ) = (X.Tq : ℝ) * X.Q - 2 := by
  have h1 : 2 ≤ X.Tq := by
    show 2 ≤ Tp D D.R.m X.T
    unfold Tp
    omega
  have h2 : 2 ≤ X.Q := by
    show 2 ≤ X.Tq + 2 * D.R.r
    omega
  have h3 : 2 ≤ X.Tq * X.Q := le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  rw [Nat.cast_sub h3]
  push_cast
  ring

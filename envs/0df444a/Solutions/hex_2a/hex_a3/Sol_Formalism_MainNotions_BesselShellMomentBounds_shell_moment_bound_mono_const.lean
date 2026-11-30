-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.shell_moment_bound_mono_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:50.058141+00:00
-- url     : https://prove2.me/submissions/31b3ea79-522c-4ebb-9f63-1a5444dab4c1

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_b8.hex_f4.Thm_Formalism_MainNotions_BesselShellMomentBounds_sizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq C1 CardSubmodulesOfIndexLePow C2 : ℝ) (hCg : 1 ≤ Cg) (hC2 : CardSubmodulesOfIndexLePow ≤ C2)
    (ha : ShellMomentBound D Ch Cg Cq C1 CardSubmodulesOfIndexLePow) : ShellMomentBound D Ch Cg Cq C1 C2 := by
  intro L lam0 ka b bv Bf μG μS νq P w j hH q hq hj
  refine (ha L lam0 ka b bv Bf μG μS νq P w j hH q hq hj).trans ?_
  obtain ⟨hn2, hnb, hbvb, hka, -, -⟩ := sizes D Ch Cg hCg L lam0 ka b bv hH.1 hH.2.1 hH.2.2.1
  apply ENNReal.ofReal_le_ofReal
  have hb1 : (1:ℝ) ≤ b := by linarith
  have hk : 0 ≤ (1 + 1 / ka) ^ (2 * D.R.rS + 2) := pow_nonneg (by have := one_div_pos.mpr hka; linarith) _
  have hH0 : 0 ≤ H1 D CardSubmodulesOfIndexLePow b ka := mul_nonneg (Real.rpow_nonneg (by linarith) _) hk
  apply pow_le_pow_left₀ hH0
  unfold H1
  refine mul_le_mul_of_nonneg_right ?_ hk
  apply Real.rpow_le_rpow_of_exponent_le hb1
  exact mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg _)
end Formalism.MainNotions.BesselShellMomentBounds

-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.shell_bounds_of_moment_energy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:43:44.168012+00:00
-- url     : https://prove2.me/submissions/366cc712-0e6d-4aae-948e-986a3d061705

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_48.hex_dc.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_bounds_of_four_clauses
import Theorems.hex_b2.hex_43.Thm_Formalism_MainNotions_BesselShellMomentBounds_majorant_ge_lowest_coordinate_sq
import Theorems.hex_e3.hex_e5.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_tail_bound_of_moment_energy
import Theorems.hex_2a.hex_a3.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_moment_bound_mono_const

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
theorem _root_.solution (D : D7) (Ch Cg Cq C1 CardSubmodulesOfIndexLePow C2 : ℝ) (hCg : 1 ≤ Cg) (hC1 : 1 ≤ C1) (constant_log_relation : 0 ≤ CardSubmodulesOfIndexLePow)
    (hC2 : CardSubmodulesOfIndexLePow + (Real.logb 2 C1 + 4 + |Ch|) ≤ C2) (hSm : ShellSmooth D) (hMe : PhMeas D) (hLow : LowestKTypeRightInvariant D Ch Cg)
    (ha : ShellMomentBound D Ch Cg Cq C1 CardSubmodulesOfIndexLePow) (hb : ShellEnergyBound D Ch Cg Cq C1) : SubmultiplicativeLocalNorm D Ch Cg Cq C1 C2 := by
  have hlog : 0 ≤ Real.logb 2 C1 := Real.logb_nonneg one_lt_two hC1
  have hC2' : CardSubmodulesOfIndexLePow ≤ C2 := by have := abs_nonneg Ch; linarith
  exact shell_bounds_of_four_clauses D Ch Cg Cq C1 C2 hLow (shell_moment_bound_mono_const D Ch Cg Cq C1 CardSubmodulesOfIndexLePow C2 hCg hC2' ha) hb
    (majorant_ge_lowest_coordinate_sq D) (shell_tail_bound_of_moment_energy D Ch Cg Cq C1 CardSubmodulesOfIndexLePow C2 hCg hC1 constant_log_relation hC2 hSm hMe ha hb)
end Formalism.MainNotions.BesselShellMomentBounds

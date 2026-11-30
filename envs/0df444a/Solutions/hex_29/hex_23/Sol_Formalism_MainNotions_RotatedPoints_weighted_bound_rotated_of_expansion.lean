-- Prove2me | solution 1 for Formalism.MainNotions.RotatedPoints.weighted_bound_rotated_of_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:09:27.749114+00:00
-- url     : https://prove2.me/submissions/a9e16f1d-73c9-43f0-95e7-0799fea31571

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Theorems.hex_55.hex_75.Thm_Formalism_MainNotions_RotatedPoints_weighted_bound_rotated_of_one_place
import Theorems.hex_54.hex_2e.Thm_Formalism_MainNotions_RotatedPoints_onePlaceR_of_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.RotatedPoints
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
variable (D)
variable {D}
namespace Formalism.MainNotions.RotatedPoints
theorem _root_.solution {Aw Ch Cg dist' C1 C2 : ℝ} {A : ℕ} (hCg : 2 ≤ Cg) (_hAw : 0 ≤ Aw)
    (hQ : QExpAtR D Ch Cg 0 (fun _ _ _ X => ∀ v, AllGaps (X.L v).lam (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4)) dist' A C1 5
      (Aw * ((D.R.rS : ℝ) + 1) ^ 2))
    (hB : BpRealR D Ch Cg dist' A C2 5) :
    theoremBRotated D Aw Ch Cg (2 * C1 + C2 + 6) := by
  exact weighted_bound_rotated_of_one_place hCg (onePlaceR_of_exp hCg hQ hB)
end Formalism.MainNotions.RotatedPoints

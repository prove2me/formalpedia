-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.interlace_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:24:45.285804+00:00
-- url     : https://prove2.me/submissions/25ea73a5-8a84-4ebc-a00a-826c4ec1b36a

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_7c.hex_c1.Thm_Formalism_MainNotions_BesselShellMomentBounds_strictAnti_of_interlace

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
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution {k0 : ℕ} {u : Fin (k0 + 1) → ℝ} {ρ : Fin k0 → ℝ} (h : Interlace u ρ)
    (l : Fin (k0 + 1)) (j : Fin k0) (hj : l.val ≤ j.val) : ρ j < u l := by
  have hA := (strictAnti_of_interlace h).antitone
  exact (h j).1.trans_le (hA (show l ≤ j.castSucc by rw [Fin.le_iff_val_le_val, Fin.coe_castSucc]; omega))
end Formalism.MainNotions.BesselShellMomentBounds

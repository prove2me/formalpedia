-- Prove2me | solution 1 for Formalism.MainNotions.abs_sub_le_of_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:06:49.30769+00:00
-- url     : https://prove2.me/submissions/3718a901-c586-4c4c-a3d6-a124270d1acf

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions
theorem _root_.solution {a b P Q : ℝ} (ha : 1 ≤ a) (hab : a * b = 1) (h1 : b * P ≤ Q) (h2 : Q ≤ a * P) :
    |Q - P| ≤ (a - 1) * P := by
  have key : (a + 1) * ((b + a - 2) * P) = (a - 1) * (a * P - b * P) := by linear_combination (2 * P) * hab
  have h3 : 0 ≤ (a + 1) * ((b + a - 2) * P) := by
    rw [key]; exact mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (b + a - 2) * P := (mul_nonneg_iff_of_pos_left (by linarith)).1 h3
  rw [abs_le]
  constructor <;> nlinarith
end Formalism.MainNotions

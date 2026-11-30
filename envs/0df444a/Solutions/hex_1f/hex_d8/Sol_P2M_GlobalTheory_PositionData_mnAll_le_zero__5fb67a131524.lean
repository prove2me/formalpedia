-- Prove2me | solution 1 for P2M_GlobalTheory_PositionData_mnAll_le_zero__5fb67a131524
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:43:14.896521+00:00
-- url     : https://prove2.me/submissions/6ea7c398-ced1-433d-b9e7-00a5d81e98c5

import Mathlib
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_39.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemIntPts
import Definitions.hex_7f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpPositionConditionsAtLetter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open GlobalTheory GlobalTheory.PositionData
namespace GlobalTheory.PositionData
theorem _root_.solution (Fl Fc : Finset ℤ) : mnAll Fl Fc ≤ 0 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)
end GlobalTheory.PositionData

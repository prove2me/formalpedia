-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.cm4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:28:56.184843+00:00
-- url     : https://prove2.me/submissions/48d76bb4-1576-460f-94d2-c852e3a2a9f5

import Mathlib
import Definitions.hex_6b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorMain
import Definitions.hex_67.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ScaledTorsionPointNonsingular
import Definitions.hex_e6.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ExistsFinitePartOneIdeleSplitCongruenceQuotient
import Definitions.hex_4e.hex_02.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorStatus
import Theorems.hex_f5.hex_8f.Thm_ReciprocityTheory_ChartRestriction_L1_cmTorsion_of_point
import Theorems.hex_19.hex_5d.Thm_ReciprocityTheory_ChartRestriction_L1_torPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM Formalism.ELL WeierstrassCurve
open Formalism.L2.Th1.E (px py IntCurve)
open Formalism.L2.Th1.A (shortW)
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution : CM4 := cmTorsion_of_point torPt
end ReciprocityTheory.ChartRestriction.L1

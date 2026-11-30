-- Prove2me | Definitions.hex_02.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNodeGapBlockLength
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNodeGapBlockLength
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:46.021344+00:00
-- url     : https://prove2.me/theorems/02384be3-a475-5e8f-a5dd-7435ead50015
-- title:
--   Sz Row Node Gap Block Length
-- statement:
--   Definitions and structural lemmas for Sz Row Node Gap Block Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowNodeGapBlockLength.lean

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_d5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowAndImp
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScaleStatement
import Definitions.hex_58.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowPpDimToLeRpowStatement
import Definitions.hex_05.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceWindowRankConditionsStatement
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceWindowRankLePolyBoundStatement
import Definitions.hex_cb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOLowerStatement
import Definitions.hex_ac.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankPolysLeTOStatement
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOPPLeBStatement
import Definitions.hex_d1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowDelTOGapStatement
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoicePolynomialLeBaseSizeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
namespace GlobalTheory.EX
end GlobalTheory.EX



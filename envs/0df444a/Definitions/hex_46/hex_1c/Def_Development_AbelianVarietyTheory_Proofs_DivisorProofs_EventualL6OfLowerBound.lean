-- Prove2me | Definitions.hex_46.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualL6OfLowerBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualL6OfLowerBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T22:01:20.808705+00:00
-- url     : https://prove2.me/theorems/461c43b4-94d4-5707-99fa-e1f06a426935
-- title:
--   Eventual L6 Of Lower Bound
-- statement:
--   Definitions and structural lemmas for Eventual L6 Of Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventualL6OfLowerBound.lean

import Mathlib
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_09.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualPointsOfRowTiesStatement
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind GlobalTheory.BigTop
namespace GlobalTheory.Fc.Ind
def lowScalarPt (C CH : ℝ) : PtP := fun _ _ _ p => (p.S true).L6 (p.N C CH)
end GlobalTheory.Fc.Ind
end



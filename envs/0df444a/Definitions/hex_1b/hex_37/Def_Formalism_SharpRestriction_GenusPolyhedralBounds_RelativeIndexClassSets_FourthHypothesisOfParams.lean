-- Prove2me | Definitions.hex_1b.hex_37.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FourthHypothesisOfParams
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FourthHypothesisOfParams
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:32:50.699794+00:00
-- url     : https://prove2.me/theorems/1b37a432-460c-556b-ae37-23530b2e40ca
-- title:
--   Fourth Hypothesis Of Params
-- statement:
--   Definitions and structural lemmas for Fourth Hypothesis Of Params, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FourthHypothesisOfParams.lean

import Definitions.hex_62.hex_57.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NonvanishingSectionCondition
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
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
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
section Run
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L)
def h0R (T : ParamsT D L P) : ℝ := 4 * (T.TO : ℝ) ^ 2 + D.R.t + 1
end Run
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
end



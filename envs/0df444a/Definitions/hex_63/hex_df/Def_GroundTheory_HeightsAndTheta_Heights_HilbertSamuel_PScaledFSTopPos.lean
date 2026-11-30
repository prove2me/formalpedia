-- Prove2me | Definitions.hex_63.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSTopPos
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSTopPos
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:40:10.670648+00:00
-- url     : https://prove2.me/theorems/63df6afb-b008-5325-b714-f814ef35f214
-- title:
--   PScaled FSTop Pos
-- statement:
--   Definitions and structural lemmas for PScaled FSTop Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PScaledFSTopPos.lean

import Mathlib
import Definitions.hex_5d.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSTopPos
import Definitions.hex_37.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFSGeomDegPos
import Definitions.hex_1c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_b1.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_WhittakerFunctional
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
namespace ScaledFSTopPos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end ScaledFSTopPos
end
end GroundTheory.Heights₂.Heights.HilbertSamuel



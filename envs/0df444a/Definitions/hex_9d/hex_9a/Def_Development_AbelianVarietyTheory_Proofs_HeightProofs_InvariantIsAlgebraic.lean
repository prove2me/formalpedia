-- Prove2me | Definitions.hex_9d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvariantIsAlgebraic
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_InvariantIsAlgebraic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:48:05.111086+00:00
-- url     : https://prove2.me/theorems/9d9ae168-95c1-5022-843f-eaa1cd23aca6
-- title:
--   Invariant Is Algebraic
-- statement:
--   Definitions and structural lemmas for Invariant Is Algebraic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/InvariantIsAlgebraic.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmHostRootComplexEqPmSqrt
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FinalJoin GlobalTheory.CompRat Formalism.MainNotions.StandardLatticesGL3
namespace GlobalTheory.WeberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.WeberField



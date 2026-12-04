-- Prove2me | Definitions.hex_00.hex_1c.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevFinIdxPI
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevFinIdxPI
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:27.982267+00:00
-- url     : https://prove2.me/theorems/001c953c-6207-5cb2-8f2b-13228f4e6ec3
-- title:
--   Lev Fin Idx PI
-- statement:
--   Definitions and structural lemmas for Lev Fin Idx PI, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LevFinIdxPI.lean

import Definitions.hex_27.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelProdIdx
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_1f.hex_d8.Def_Formalism_PeriodIntegrals_LevelProdIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]



-- Prove2me | Definitions.hex_7e.hex_e8.Def_Development_AutomorphicArithmetic_ShortNorms_hostExOneOf
-- name    : Development_AutomorphicArithmetic_ShortNorms_hostExOneOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:44:53.573124+00:00
-- url     : https://prove2.me/theorems/7ee8fb96-7d40-52c0-8d84-9c1c3a2bcd35
-- title:
--   host Ex One Of
-- statement:
--   Definitions and structural lemmas for host Ex One Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ShortNorms/hostExOneOf.lean

import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imports
import Definitions.hex_ce.hex_51.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairHyp
import Definitions.hex_25.hex_fa.Def_Development_AutomorphicArithmetic_MeanSquareBounds_pairEx
import Definitions.hex_d9.hex_ad.Def_Development_AutomorphicArithmetic_CoprimeRanks_AdmChi
import Definitions.hex_7e.hex_d0.Def_Development_AutomorphicArithmetic_CoprimeRanks_FieldAny
import Theorems.hex_3b.hex_29.Thm_QH_pairEx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX UpperTheory.Top HostParam.Seam



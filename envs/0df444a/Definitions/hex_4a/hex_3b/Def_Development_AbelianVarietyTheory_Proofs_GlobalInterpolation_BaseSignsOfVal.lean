-- Prove2me | Definitions.hex_4a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BaseSignsOfVal
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BaseSignsOfVal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T11:43:48.574991+00:00
-- url     : https://prove2.me/theorems/4a3bf67c-797a-50f3-87dd-fb42569dd185
-- title:
--   Base Signs Of Val
-- statement:
--   Definitions and structural lemmas for Base Signs Of Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BaseSignsOfVal.lean

import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Fc.Sg
open GlobalTheory.LvT.WtSign Formalism.MainNotions.product_first_zeroth_parts
end GlobalTheory.Fc.Sg



-- Prove2me | Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NuRowSuccEqWt
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NuRowSuccEqWt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:36:55.07624+00:00
-- url     : https://prove2.me/theorems/38c1e7d0-941b-5628-b90d-ae97d78fda40
-- title:
--   Nu Row Succ Eq Wt
-- statement:
--   Definitions and structural lemmas for Nu Row Succ Eq Wt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NuRowSuccEqWt.lean

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColPeriod
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recWts)
end GlobalTheory.ColPeriod



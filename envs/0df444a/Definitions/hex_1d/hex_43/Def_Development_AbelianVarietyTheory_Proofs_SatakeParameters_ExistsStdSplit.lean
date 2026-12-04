-- Prove2me | Definitions.hex_1d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStdSplit
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStdSplit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T18:08:28.099026+00:00
-- url     : https://prove2.me/theorems/1d438f8c-41f4-5ad3-bff0-b05e587d4efd
-- title:
--   Exists Std Split
-- statement:
--   Definitions and structural lemmas for Exists Std Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStdSplit.lean

import Mathlib
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace GlobalTheory.ColPeriod
open Formalism.L2.Col Formalism.HermitianLatticesTheory GlobalTheory.StdReps
end GlobalTheory.ColPeriod



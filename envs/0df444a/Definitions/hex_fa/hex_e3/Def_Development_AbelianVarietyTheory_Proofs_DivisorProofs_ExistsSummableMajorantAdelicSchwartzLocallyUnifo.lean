-- Prove2me | Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:47:08.313049+00:00
-- url     : https://prove2.me/theorems/fae366d9-53eb-5acd-9ec9-b7d1bdc8b49d
-- title:
--   Exists Summable Majorant Adelic Schwartz Locally Unifo
-- statement:
--   Definitions and structural lemmas for Exists Summable Majorant Adelic Schwartz Locally Unifo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSummableMajorantAdelicSchwartzLocallyUnifo.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace GlobalTheory.SchwartzMajorant
variable (F : Type) [Field F] [NumberField F]
end GlobalTheory.SchwartzMajorant



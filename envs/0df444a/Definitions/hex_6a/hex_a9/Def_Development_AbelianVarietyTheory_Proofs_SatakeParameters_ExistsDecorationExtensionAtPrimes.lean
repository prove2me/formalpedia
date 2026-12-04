-- Prove2me | Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:03:57.447294+00:00
-- url     : https://prove2.me/theorems/6aa943ed-41b5-507a-80ce-74b350aca072
-- title:
--   Exists Decoration Extension At Primes
-- statement:
--   Definitions and structural lemmas for Exists Decoration Extension At Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDecorationExtensionAtPrimes.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
namespace GlobalTheory.FrameDeco
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end GlobalTheory.FrameDeco


